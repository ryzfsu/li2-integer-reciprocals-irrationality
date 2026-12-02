/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Edges08_08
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

def q11EdgeS005G018082PE : List EV := [q11EdgeS005G018082P00, q11EdgeS005G018082P01, q11EdgeS005G018082P02, q11EdgeS005G018082P03, q11EdgeS005G018082P04, q11EdgeS005G018082P05, q11EdgeS005G018082P06, q11EdgeS005G018082P07, q11EdgeS005G018082P08]
def q11EdgeS005G018082FE : List EV := [q11EdgeS005G018082F00, q11EdgeS005G018082F01, q11EdgeS005G018082F02, q11EdgeS005G018082F03, q11EdgeS005G018082F04]
theorem q11EdgeS005G018082PE_exact : q11PEdges q11EdgeS005G018082X q11EdgeS005G018082Y = q11EdgeS005G018082PE := by
  change [edge (q11EdgeS005G018082X - pinnedEdge 0) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 1) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 2) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 3) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 4) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 5) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 6) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 7) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X - pinnedEdge 8) q11EdgeS005G018082Y] = q11EdgeS005G018082PE
  rw [q11EdgeS005G018082P00_exact, q11EdgeS005G018082P01_exact, q11EdgeS005G018082P02_exact, q11EdgeS005G018082P03_exact, q11EdgeS005G018082P04_exact, q11EdgeS005G018082P05_exact, q11EdgeS005G018082P06_exact, q11EdgeS005G018082P07_exact, q11EdgeS005G018082P08_exact]
  rfl
theorem q11EdgeS005G018082FE_exact : q11FEdges q11EdgeS005G018082X q11EdgeS005G018082Y = q11EdgeS005G018082FE := by
  change [edge (q11EdgeS005G018082X + frequencyEdge 0) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X + frequencyEdge 1) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X + frequencyEdge 2) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X + frequencyEdge 3) q11EdgeS005G018082Y, edge (q11EdgeS005G018082X + frequencyEdge 4) q11EdgeS005G018082Y] = q11EdgeS005G018082FE
  rw [q11EdgeS005G018082F00_exact, q11EdgeS005G018082F01_exact, q11EdgeS005G018082F02_exact, q11EdgeS005G018082F03_exact, q11EdgeS005G018082F04_exact]
  rfl
def q11EdgeS005G018082W : QI := ⟨((-24982189693860956806774235439267892785318250542160033 : Rat) / 7940282955055895874864414720000000000000000000000000), ((-12491094838763247715365658869886770754133453892172051 : Rat) / 3970141477527947937432207360000000000000000000000000)⟩
def q11EdgeS005G018082D : QI := ⟨((48021579025602680583220046409858304162019625217 : Rat) / 16261699491954474751722321346560000000000000000), ((16007193036554447989540113831588933376985082031 : Rat) / 5420566497318158250574107115520000000000000000)⟩
theorem q11EdgeS005G018082WCore_exact : q11WIcore q11EdgeS005G018082X q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 = q11EdgeS005G018082W := by
  exact q11WICore082_exact q11EdgeS005G018082X q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G018082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G018082X = (Li2Lean.P0.Q11Data.N3.frac (9821070112840842305609) (19719906039674818205000)) := by unfold q11EdgeS005G018082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G018082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (870800999) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (870801001) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G018082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-166018523) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-20752315) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G018082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8144621) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (509039) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G018082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18555459) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (37110919) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G018082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1857706523) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-232213315) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G018082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3967729873) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-7935459743) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G018082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4922147777) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-19688591105) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G018082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38339680881) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-38339680547) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G018082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8092157589) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-32368630353) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G018082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (35278928093) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (141115712377) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G018082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (195396167019) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (390792334041) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G018082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1864736686521) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (932368343265) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G018082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3281468309091) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1640734154549) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G018082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4959103688955) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4959103688965) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G018082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19217844585) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (19217844589) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G018082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-400504251289) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-100126062821) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G018082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-264198275069) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-264198274993) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G018082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((870800999 : Int) * (549755813888) - (-32368630353) * (549755813888)) * (68719476736) = (4154928919) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (870800999) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-32368630353) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4154928919) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((870801001 : Int) * (137438953472) - (-8092157589) * (549755813888)) * (549755813888) = (33239431357) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (870801001) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-8092157589) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (33239431357) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4154928919) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (33239431357) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((19217844585 : Int) * (274877906944) - (-100126062821) * (1099511627776)) * (1099511627776) = (419722095869) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (19217844585) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-100126062821) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (419722095869) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((19217844589 : Int) * (1099511627776) - (-400504251289) * (1099511627776)) * (549755813888) = (209861047939) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (19217844589) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-400504251289) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (209861047939) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (419722095869) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (209861047939) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((4154928919 : Int) * (1099511627776) + (419722095869) * (68719476736)) * (1099511627776) = (486200958573) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (4154928919) (68719476736)) + (Li2Lean.P0.Q11Data.N3.frac (419722095869) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (486200958573) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((33239431357 : Int) * (549755813888) + (209861047939) * (549755813888)) * (8589934592) = (3798444989) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (33239431357) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (209861047939) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3798444989) (8589934592)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (486200958573) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3798444989) (8589934592))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((9821070112840842305609 : Int) * (1257187716482548928405104471)) * (10338910097729031087063040000000000000000000000000) = (12346928708577387668447499600948971066560154277839) * (19719906039674818205000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (9821070112840842305609) (19719906039674818205000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12346928708577387668447499600948971066560154277839) (10338910097729031087063040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((9821070112840842305609 : Int) * (157148464642155793327314923)) * (1292363762216128885882880000000000000000000000000) = (1543366089375902114427166315884397353452552303107) * (19719906039674818205000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (9821070112840842305609) (19719906039674818205000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1543366089375902114427166315884397353452552303107) (1292363762216128885882880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (19719906039674818205000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (19719906039674818205000) ≤ (9821070112840842305609) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (9821070112840842305609) (19719906039674818205000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12346928708577387668447499600948971066560154277839) (10338910097729031087063040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1543366089375902114427166315884397353452552303107) (1292363762216128885882880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((35278928093 : Int) * (1099511627776) - (19217844589) * (274877906944)) * (1099511627776) = (121897867783) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (35278928093) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (19217844589) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (121897867783) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((141115712377 : Int) * (1099511627776) - (19217844585) * (1099511627776)) * (68719476736) = (7618616737) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (141115712377) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (19217844585) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7618616737) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (121897867783) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (7618616737) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((12346928708577387668447499600948971066560154277839 : Int) * (1099511627776) + (121897867783) * (10338910097729031087063040000000000000000000000000)) * (10338910097729031087063040000000000000000000000000) = (13493156783184027598155814205476921353425388652839) * (10338910097729031087063040000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (12346928708577387668447499600948971066560154277839) (10338910097729031087063040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (121897867783) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13493156783184027598155814205476921353425388652839) (10338910097729031087063040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1543366089375902114427166315884397353452552303107 : Int) * (68719476736) + (7618616737) * (1292363762216128885882880000000000000000000000000)) * (1292363762216128885882880000000000000000000000000) = (1686644598712310687591195720605657424253333553107) * (1292363762216128885882880000000000000000000000000) * (68719476736) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1543366089375902114427166315884397353452552303107) (1292363762216128885882880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7618616737) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (1686644598712310687591195720605657424253333553107) (1292363762216128885882880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13493156783184027598155814205476921353425388652839) (10338910097729031087063040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1686644598712310687591195720605657424253333553107) (1292363762216128885882880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((13493156783184027598155814205476921353425388652839 : Int) * (2000000000000000000000) + (1693147180559945309417) * (10338910097729031087063040000000000000000000000000)) * (10338910097729031087063040000000000000000000000000) = (22245805024200356399606088545125084252717712492839) * (10338910097729031087063040000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (13493156783184027598155814205476921353425388652839) (10338910097729031087063040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (22245805024200356399606088545125084252717712492839) (10338910097729031087063040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((1686644598712310687591195720605657424253333553107 : Int) * (1000000000000000000000) + (846573590279972654709) * (1292363762216128885882880000000000000000000000000)) * (1292363762216128885882880000000000000000000000000) = (2780725628839351787773126194942785851107815473107) * (1292363762216128885882880000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1686644598712310687591195720605657424253333553107) (1292363762216128885882880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2780725628839351787773126194942785851107815473107) (1292363762216128885882880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22245805024200356399606088545125084252717712492839) (10338910097729031087063040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2780725628839351787773126194942785851107815473107) (1292363762216128885882880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((870800999 : Int) * (137438953472) - (-20752315) * (549755813888)) * (549755813888) = (953810259) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (870800999) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-20752315) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (953810259) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((870801001 : Int) * (1099511627776) - (-166018523) * (549755813888)) * (1099511627776) = (1907620525) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (870801001) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-166018523) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1907620525) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (953810259) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1907620525) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (953810259)) * (17179869184000000000000) = (2225557271) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (953810259) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (1907620525)) * (4123168604160000000000) = (534133747) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1907620525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((-166018523 : Int) * (68719476736) - (509039) * (1099511627776)) * (1099511627776) = (-174163147) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (-166018523) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (509039) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-174163147) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((-20752315 : Int) * (1099511627776) - (8144621) * (137438953472)) * (1099511627776) = (-174163141) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (-20752315) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (8144621) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-174163141) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-174163147) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-174163141) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-174163147)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-174163147) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-174163141)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-174163141) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((8144621 : Int) * (274877906944) - (37110919) * (1099511627776)) * (1099511627776) = (-140299055) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (8144621) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (37110919) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-140299055) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((509039 : Int) * (137438953472) - (18555459) * (68719476736)) * (137438953472) = (-17537381) * (68719476736) * (137438953472) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (509039) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (18555459) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-17537381) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-140299055) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-17537381) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-140299055)) * (3298534883328000000000) = (-120884647227098183) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-140299055) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-120884647227098183) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-17537381)) * (2061584302080000000000) = (-75552900747343393) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-17537381) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-75552900747343393) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-120884647227098183) (3298534883328000000000)), (Li2Lean.P0.Q11Data.N3.frac (-75552900747343393) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((18555459 : Int) * (137438953472) - (-232213315) * (137438953472)) * (68719476736) = (125384387) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (18555459) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-232213315) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (125384387) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((37110919 : Int) * (1099511627776) - (-1857706523) * (274877906944)) * (1099511627776) = (2006150199) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (37110919) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-1857706523) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2006150199) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (125384387) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (2006150199) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (125384387)) * (25769803776000000000000) = (25946936529229198723) * (375000000000) * (68719476736) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (125384387) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (25946936529229198723) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (2006150199)) * (137438953472000000000000) = (138383661972080373757) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (2006150199) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (138383661972080373757) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25946936529229198723) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (138383661972080373757) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0376 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((-1857706523 : Int) * (1099511627776) - (-7935459743) * (1099511627776)) * (274877906944) = (1519438305) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-1857706523) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-7935459743) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1519438305) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((-232213315 : Int) * (549755813888) - (-3967729873) * (137438953472)) * (549755813888) = (3038876613) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-232213315) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-3967729873) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3038876613) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1519438305) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3038876613) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (1519438305)) * (137438953472000000000) = (528469134822278419) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1519438305) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (528469134822278419) (137438953472000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (3038876613)) * (1374389534720000000000) = (5284691353439868027) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (3038876613) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5284691353439868027) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (528469134822278419) (137438953472000000000)), (Li2Lean.P0.Q11Data.N3.frac (5284691353439868027) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((-3967729873 : Int) * (1099511627776) - (-19688591105) * (549755813888)) * (1099511627776) = (11753131359) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-3967729873) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-19688591105) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11753131359) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-7935459743 : Int) * (274877906944) - (-4922147777) * (1099511627776)) * (1099511627776) = (11753131365) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-7935459743) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-4922147777) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11753131365) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11753131359) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (11753131365) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11753131359)) * (34359738368000000000000) = (315041516762873803543) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11753131359) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (315041516762873803543) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (11753131365)) * (6871947673600000000000) = (63008303384740641321) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11753131365) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (63008303384740641321) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (315041516762873803543) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (63008303384740641321) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((-4922147777 : Int) * (1099511627776) - (-38339680547) * (274877906944)) * (1099511627776) = (18651089439) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-4922147777) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-38339680547) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18651089439) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-19688591105 : Int) * (1099511627776) - (-38339680881) * (1099511627776)) * (68719476736) = (1165693111) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-19688591105) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-38339680881) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1165693111) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18651089439) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1165693111) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (18651089439)) * (34359738368000000000000) = (582846544962532970187) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18651089439) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (582846544962532970187) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (1165693111)) * (6442450944000000000000) = (109283729155084306889) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1165693111) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (109283729155084306889) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (582846544962532970187) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (109283729155084306889) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-38339680881 : Int) * (549755813888) - (-32368630353) * (1099511627776)) * (1099511627776) = (26397579825) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-38339680881) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-32368630353) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (26397579825) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-38339680547 : Int) * (137438953472) - (-8092157589) * (1099511627776)) * (1099511627776) = (26397580165) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-38339680547) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-8092157589) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (26397580165) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26397579825) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (26397580165) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (26397579825)) * (1374389534720000000000) = (32996974780898032269) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26397579825) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32996974780898032269) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (26397580165)) * (20615843020800000000000) = (494954628088470483967) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26397580165) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (494954628088470483967) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32996974780898032269) (1374389534720000000000)), (Li2Lean.P0.Q11Data.N3.frac (494954628088470483967) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((195396167019 : Int) * (1099511627776) - (141115712377) * (274877906944)) * (1099511627776) = (640468955699) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (195396167019) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (141115712377) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (640468955699) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((390792334041 : Int) * (274877906944) - (35278928093) * (549755813888)) * (549755813888) = (320234477855) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (390792334041) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (35278928093) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (320234477855) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (640468955699) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (320234477855) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (640468955699)) * (206158430208000000000000) = (93450275029350132817909) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (640468955699) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (320234477855)) * (20615843020800000000000) = (9345027503095513336661) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (320234477855) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1864736686521 : Int) * (549755813888) - (390792334041) * (1099511627776)) * (1099511627776) = (1083152018439) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1864736686521) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (390792334041) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1083152018439) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((932368343265 : Int) * (274877906944) - (195396167019) * (549755813888)) * (549755813888) = (541576009227) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (932368343265) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (195396167019) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (541576009227) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1083152018439) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (541576009227) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1083152018439)) * (109951162777600000000000) = (23543344462821060775353) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1083152018439) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23543344462821060775353) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (541576009227)) * (54975581388800000000000) = (11771672231573550056629) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (541576009227) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (11771672231573550056629) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23543344462821060775353) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (11771672231573550056629) (54975581388800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((3281468309091 : Int) * (549755813888) - (932368343265) * (1099511627776)) * (1099511627776) = (1416731622561) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (3281468309091) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (932368343265) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1416731622561) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1640734154549 : Int) * (1099511627776) - (1864736686521) * (549755813888)) * (1099511627776) = (1416731622577) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1640734154549) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1864736686521) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1416731622577) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1416731622561) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1416731622577) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1416731622561)) * (549755813888000000000000) = (3158147799372210546429) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1416731622561) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3158147799372210546429) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1416731622577)) * (549755813888000000000000) = (3158147799407877403853) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1416731622577) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3158147799407877403853) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3158147799372210546429) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3158147799407877403853) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((4959103688955 : Int) * (549755813888) - (1640734154549) * (1099511627776)) * (1099511627776) = (1677635379857) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (4959103688955) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1640734154549) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1677635379857) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((4959103688965 : Int) * (1099511627776) - (3281468309091) * (1099511627776)) * (549755813888) = (838817689937) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (4959103688965) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3281468309091) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (838817689937) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1677635379857) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (838817689937) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1677635379857)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1677635379857) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (838817689937)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (838817689937) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (1292363762216128885882880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (646181881108064442941440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((486200958573 : Int) * (1292363762216128885882880000000000000000000000000) - (2780725628839351787773126194942785851107815473107) * (1099511627776)) * (646181881108064442941440000000000000000000000000) = (-1104622998604602976530056773017293985658277853741) * (1099511627776) * (1292363762216128885882880000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (486200958573) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2780725628839351787773126194942785851107815473107) (1292363762216128885882880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1104622998604602976530056773017293985658277853741) (646181881108064442941440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((3798444989 : Int) * (10338910097729031087063040000000000000000000000000) - (22245805024200356399606088545125084252717712492839) * (8589934592)) * (10338910097729031087063040000000000000000000000000) = (-17673967970980529226738154905903892846467712492839) * (8589934592) * (10338910097729031087063040000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (3798444989) (8589934592)) - (Li2Lean.P0.Q11Data.N3.frac (22245805024200356399606088545125084252717712492839) (10338910097729031087063040000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17673967970980529226738154905903892846467712492839) (10338910097729031087063040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1104622998604602976530056773017293985658277853741) (646181881108064442941440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-17673967970980529226738154905903892846467712492839) (10338910097729031087063040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (17179869184000000000000) + (2225557271) * (1)) * (17179869184000000000000) = (2225557271) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (4123168604160000000000) + (534133747) * (1)) * (4123168604160000000000) = (534133747) * (1) * (4123168604160000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((2225557271 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (2225557271) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((534133747 : Int) * (1) + (0) * (4123168604160000000000)) * (4123168604160000000000) = (534133747) * (4123168604160000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((2225557271 : Int) * (3298534883328000000000) + (-120884647227098183) * (17179869184000000000000)) * (412316860416000000000000) = (-15110580849973898371) * (17179869184000000000000) * (3298534883328000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (2225557271) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-120884647227098183) (3298534883328000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-15110580849973898371) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((534133747 : Int) * (2061584302080000000000) + (-75552900747343393) * (4123168604160000000000)) * (4123168604160000000000) = (-151105800960553039) * (4123168604160000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (534133747) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-75552900747343393) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-151105800960553039) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-15110580849973898371) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-151105800960553039) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-15110580849973898371 : Int) * (25769803776000000000000) + (25946936529229198723) * (412316860416000000000000)) * (137438953472000000000000) = (133346801205897760399) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-15110580849973898371) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (25946936529229198723) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (133346801205897760399) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-151105800960553039 : Int) * (137438953472000000000000) + (138383661972080373757) * (4123168604160000000000)) * (412316860416000000000000) = (400040405820185817371) * (4123168604160000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-151105800960553039) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (138383661972080373757) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (400040405820185817371) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (133346801205897760399) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (400040405820185817371) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((133346801205897760399 : Int) * (137438953472000000000) + (528469134822278419) * (137438953472000000000000)) * (137438953472000000000000) = (661815936028176179399) * (137438953472000000000000) * (137438953472000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (133346801205897760399) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (528469134822278419) (137438953472000000000)) = (Li2Lean.P0.Q11Data.N3.frac (661815936028176179399) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((400040405820185817371 : Int) * (1374389534720000000000) + (5284691353439868027) * (412316860416000000000000)) * (412316860416000000000000) = (1985447811852146225471) * (412316860416000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (400040405820185817371) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5284691353439868027) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1985447811852146225471) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (661815936028176179399) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1985447811852146225471) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((661815936028176179399 : Int) * (34359738368000000000000) + (315041516762873803543) * (137438953472000000000000)) * (137438953472000000000000) = (1921982003079671393571) * (137438953472000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (661815936028176179399) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (315041516762873803543) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1921982003079671393571) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((1985447811852146225471 : Int) * (6871947673600000000000) + (63008303384740641321) * (412316860416000000000000)) * (412316860416000000000000) = (5765946014936584704731) * (412316860416000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (1985447811852146225471) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (63008303384740641321) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5765946014936584704731) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1921982003079671393571) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5765946014936584704731) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((1921982003079671393571 : Int) * (34359738368000000000000) + (582846544962532970187) * (137438953472000000000000)) * (137438953472000000000000) = (4253368182929803274319) * (137438953472000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (1921982003079671393571) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (582846544962532970187) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4253368182929803274319) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((5765946014936584704731 : Int) * (6442450944000000000000) + (109283729155084306889) * (412316860416000000000000)) * (412316860416000000000000) = (12760104680861980345627) * (412316860416000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (5765946014936584704731) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (109283729155084306889) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12760104680861980345627) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4253368182929803274319) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12760104680861980345627) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((4253368182929803274319 : Int) * (1374389534720000000000) + (32996974780898032269) * (137438953472000000000000)) * (137438953472000000000000) = (7553065661019606501219) * (137438953472000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (4253368182929803274319) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (32996974780898032269) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((12760104680861980345627 : Int) * (20615843020800000000000) + (494954628088470483967) * (412316860416000000000000)) * (137438953472000000000000) = (7553065747543796674989) * (412316860416000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (12760104680861980345627) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (494954628088470483967) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (7553065661019606501219)) * (68719476736000000000000) = (7553065661019606501219) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (7553065747543796674989)) * (68719476736000000000000) = (7553065747543796674989) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (646181881108064442941440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (330845123127328994786017280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-1104622998604602976530056773017293985658277853741 : Int) * (68719476736000000000000) - (7553065747543796674989) * (646181881108064442941440000000000000000000000000)) * (330845123127328994786017280000000000000000000000000) = (-601930683013352112591325637460067422359856864631017) * (646181881108064442941440000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-1104622998604602976530056773017293985658277853741) (646181881108064442941440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7553065747543796674989) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-601930683013352112591325637460067422359856864631017) (330845123127328994786017280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (10338910097729031087063040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (330845123127328994786017280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-17673967970980529226738154905903892846467712492839 : Int) * (68719476736000000000000) - (7553065661019606501219) * (10338910097729031087063040000000000000000000000000)) * (330845123127328994786017280000000000000000000000000) = (-601930682382607650917830089872347406998073977505223) * (10338910097729031087063040000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-17673967970980529226738154905903892846467712492839) (10338910097729031087063040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7553065661019606501219) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-601930682382607650917830089872347406998073977505223) (330845123127328994786017280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-601930683013352112591325637460067422359856864631017) (330845123127328994786017280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-601930682382607650917830089872347406998073977505223) (330845123127328994786017280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (93450275029350132817909) * (1)) * (206158430208000000000000) = (93450275029350132817909) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (20615843020800000000000) + (9345027503095513336661) * (1)) * (20615843020800000000000) = (9345027503095513336661) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((93450275029350132817909 : Int) * (109951162777600000000000) + (23543344462821060775353) * (206158430208000000000000)) * (1649267441664000000000000) = (1100752367177116974173567) * (206158430208000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (93450275029350132817909) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23543344462821060775353) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1100752367177116974173567) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (6597069766656000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((9345027503095513336661 : Int) * (54975581388800000000000) + (11771672231573550056629) * (20615843020800000000000)) * (6597069766656000000000) = (4403009468779390274527) * (20615843020800000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (9345027503095513336661) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (11771672231573550056629) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4403009468779390274527) (6597069766656000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1100752367177116974173567) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4403009468779390274527) (6597069766656000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((1100752367177116974173567 : Int) * (549755813888000000000000) + (3158147799372210546429) * (1649267441664000000000000)) * (824633720832000000000000) = (555113405287616802906427) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (1100752367177116974173567) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3158147799372210546429) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (6597069766656000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((4403009468779390274527 : Int) * (549755813888000000000000) + (3158147799407877403853) * (6597069766656000000000)) * (1649267441664000000000000) = (1110226810593071200843309) * (6597069766656000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (4403009468779390274527) (6597069766656000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3158147799407877403853) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((555113405287616802906427 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (555113405287616802906427) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1110226810593071200843309 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1110226810593071200843309) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (330845123127328994786017280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (7940282955055895874864414720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-601930683013352112591325637460067422359856864631017 : Int) * (1649267441664000000000000) - (1110226810593071200843309) * (330845123127328994786017280000000000000000000000000)) * (7940282955055895874864414720000000000000000000000000) = (-19791445861955024727712870556618114051099539604660033) * (330845123127328994786017280000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-601930683013352112591325637460067422359856864631017) (330845123127328994786017280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1110226810593071200843309) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-19791445861955024727712870556618114051099539604660033) (7940282955055895874864414720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (330845123127328994786017280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (3970141477527947937432207360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-601930682382607650917830089872347406998073977505223 : Int) * (824633720832000000000000) - (555113405287616802906427) * (330845123127328994786017280000000000000000000000000)) * (3970141477527947937432207360000000000000000000000000) = (-9895722923365639895799105030830914697234586704672051) * (330845123127328994786017280000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-601930682382607650917830089872347406998073977505223) (330845123127328994786017280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (555113405287616802906427) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9895722923365639895799105030830914697234586704672051) (3970141477527947937432207360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-19791445861955024727712870556618114051099539604660033) (7940282955055895874864414720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9895722923365639895799105030830914697234586704672051) (3970141477527947937432207360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-264198274993) * (51539607552000000000000)) * (51539607552000000000000) = (16846307710722333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-264198274993) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-264198275069) * (103079215104000000000000)) * (103079215104000000000000) = (33692615428654219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-264198275069) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G018082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (16846307710722333314171)) * (25769803776000000000000) = (16846307710722333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (33692615428654219454039)) * (51539607552000000000000) = (33692615428654219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G018082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (7940282955055895874864414720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (7940282955055895874864414720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-19791445861955024727712870556618114051099539604660033 : Int) * (51539607552000000000000) - (33692615428654219454039) * (7940282955055895874864414720000000000000000000000000)) * (7940282955055895874864414720000000000000000000000000) = (-24982189693860956806774235439267892785318250542160033) * (7940282955055895874864414720000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-19791445861955024727712870556618114051099539604660033) (7940282955055895874864414720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (33692615428654219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-24982189693860956806774235439267892785318250542160033) (7940282955055895874864414720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3970141477527947937432207360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (3970141477527947937432207360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-9895722923365639895799105030830914697234586704672051 : Int) * (25769803776000000000000) - (16846307710722333314171) * (3970141477527947937432207360000000000000000000000000)) * (3970141477527947937432207360000000000000000000000000) = (-12491094838763247715365658869886770754133453892172051) * (3970141477527947937432207360000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-9895722923365639895799105030830914697234586704672051) (3970141477527947937432207360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (16846307710722333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12491094838763247715365658869886770754133453892172051) (3970141477527947937432207360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G018082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-24982189693860956806774235439267892785318250542160033) (7940282955055895874864414720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-12491094838763247715365658869886770754133453892172051) (3970141477527947937432207360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G018082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-24982189693860956806774235439267892785318250542160033) (7940282955055895874864414720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-12491094838763247715365658869886770754133453892172051) (3970141477527947937432207360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G018082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G018082FS48.v))) q11EdgeS005G018082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082E0.g q11EdgeS005G018082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G018082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F00.g q11EdgeS005G018082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P00.g q11EdgeS005G018082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P01.g q11EdgeS005G018082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P02.g q11EdgeS005G018082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P03.g q11EdgeS005G018082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P04.g q11EdgeS005G018082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P05.g q11EdgeS005G018082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P06.g q11EdgeS005G018082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082P07.g q11EdgeS005G018082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F01.g q11EdgeS005G018082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F02.g q11EdgeS005G018082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F03.g q11EdgeS005G018082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G018082F04.g q11EdgeS005G018082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G018082FS48.v))) = q11EdgeS005G018082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G018082DCore_exact : q11DIcore q11EdgeS005G018082Xp q11EdgeS005G018082Yp q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 = q11EdgeS005G018082D := by
  refine q11DICore082_exact q11EdgeS005G018082Xp q11EdgeS005G018082Yp q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 q11EdgeGlobals082L11 q11EdgeS005G018082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G018082Xp = N3.frac (-4386622898298600000) (3943981207934963641) := by simp only [q11EdgeS005G018082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G018082Yp = N3.frac (-445171696617106673789) (788796241586992728200) := by simp only [q11EdgeS005G018082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G018082FS48.c0 = N3.frac (37195253372734063010381522589486332990864079145244932956973543531818057995415152046548090395736663937829919137909600736919441071180417441798854173071663050573661012724626320225270654765643958753281765958023118542785332998023684143892088060001302594920251451283774245998990305801032924948662456986487335912027987462738837460880824867825641674563740650818747392745556739077844913483421174338169603355262071041035970200384808590982342201007040857890585958829862948228441298371857268042778106052362770901805838836309750264711428397729634396053064473776179260936300540375557437574125829771456127701667196220950934827554299894408946043625730661992107974154278777972742926443516553054850327738385291549267405242808042697179082531101005228600062964635871415525737270130194779353533331285501261145949584903791941228123127762763827465536483118344677916934804638457385109605456313799768273358269949627521) (40259852055604110887657705121052238205188064761512641276908941831971051848366058764965912269283252214020726342260882992684049019512033984792976088143614943321677023889995842125208810762824438113511647415511820590729399182274808228946792109902927917800518585423457259733689130766478377738246077871715432740488486287076211431597804607656803401899734416049562978521591094559460984467739211665953839649561734217507698948889631116288348722591049738282981540146063833650165040267523665691421037748484987136358281720391515292081927194119299674166826872630388319752751411579746657081463712880895817586545888881515320254840234576503545690314885378130313699124623276519396774376286810357484873145461490869054183354635154818988766011434911888949824345063884193670699422149802900862017780297744794250106482703483780201209493954463285885571102537521781352032115240128664373520750428681816273358269949627521) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G018082FS48.c1 = N3.frac (-19436869684881676367767164386565087763531594702831195448918620041052546320751684881000671045076491729477201631149153168898453357797656981176712279635978576112331314218459478117223134358937606562765452639926414028652668366842745016948916256631692162651436063723843910087602244942575021358715248754074160455540672697309129719849856560165002142288284027451994497634406395673273947290383223512105017710300832740480426349138276448864458411125328756267269626491831654182885229933614084920358605903839326042678765738393070960536867941777146627258494146088405173730033112903368073293065470813100230832432115454303629904332733486180289651384459426220467848230303290428417921034234904732542238903701775082792697789824588722758520585280612293978446912036490417005085312618663490928417062409632572113313937050051682353197450045527094407471930817856545122661320422675026236646234461240077308192155121440036843562480627963961) (158784099941544430236895031216269877488232483703626732208229005391335653738655214268431298189376362668114528552708901964796655156337093180274272814976572408101755496255877421132196986627645325756114794284776761859707560455340141069697178848705880648425799718351661137673072882891648907435041441065428121501267689827043508120523653239628946766367602022251957574414808159538425673672971281622919005685032823196863618110509642794589401370593405441741774459581145304049376644991488216214150774532980177904755775330883467552025231840940855950625882780205964284468309564493147676888855848017160680490738034744195449649919317379948061564409597971731709695996546422153001540484419341786401911744589665928255595143632420443158458469380072201867211037089757910232956410821288466503657993216474515478419162452286004249041641347749854375593262842653385398443417577227593765018553466392221974604453232795878843562480627963961) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G018082FS48.s0 = N3.frac (-15406778186150596464371129593832709783574078331777061418642957816887004346243376658303265966127414714274349017986516930692588256771616862527734177715699961089038594561753892735250658193371223449134349364751603547548454050533933331720577526306551078883884172114636686330662752780855133477052474122043283468123582434955632776057391238823552617698302509796459550903985760739859797700046979395681816820105663363845340055911764125685659565529640627193605136826789535212384006503567511035529591459986594328319296750427317273985234305974182345484374641150078735741920261842274038112934066777406535250322641893013896700904761711566966371399985685847191757516933435774773946459559364819586502521634974496889206854110179469232871798839632400263685575170810587913993713444477447257180729015206655857177124581916796670173449112675088599736550140905410883177015508058533937681666089599397483870496000000000) (40259852055604110887657705121052238205188064761512641276908941831971051848366058764965912269283252214020726342260882992684049019512033984792976088143614943321677023889995842125208810762824438113511647415511820590729399182274808228946792109902927917800518585423457259733689130766478377738246077871715432740488486287076211431597804607656803401899734416049562978521591094559460984467739211665953839649561734217507698948889631116288348722591049738282981540146063833650165040267523665691421037748484987136358281720391515292081927194119299674166826872630388319752751411579746657081463712880895817586545888881515320254840234576503545690314885378130313699124623276519396774376286810357484873145461490869054183354635154818988766011434911888949824345063884193670699422149802900862017780297744794250106482703483780201209493954463285885571102537521781352032115240128664373520750428681816273358269949627521) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G018082FS48.s1 = N3.frac (157589969512971534227058907358729087629791925453911369758312564682594468145524170993000066486691411227571898827265027598756083714515823031674592153204399496985796278897483287913091062528505873621167359411094957683070286084278561119522691495361385890464621477182045987418235223484227041969747857412466883469143855147847050482799372090432722066302227312932618089112318567259368698757322128333901217390123704626506771350749545765302640646400532867008931105443491265317733708137268302996876287836967148697295409348328206509112780724752198440455329430246131702779944400210848647366885794039276127971005522453498573070867504875918768500506880611652876409425576961288108959473611381295526869868236984522062068106145681940970550690402577312271456177810110347865508866149077175179239699599126168600704007133158132029171978716040968703322486828021377901601368169732790319565232604549076938139352889292271164982518000000000) (158784099941544430236895031216269877488232483703626732208229005391335653738655214268431298189376362668114528552708901964796655156337093180274272814976572408101755496255877421132196986627645325756114794284776761859707560455340141069697178848705880648425799718351661137673072882891648907435041441065428121501267689827043508120523653239628946766367602022251957574414808159538425673672971281622919005685032823196863618110509642794589401370593405441741774459581145304049376644991488216214150774532980177904755775330883467552025231840940855950625882780205964284468309564493147676888855848017160680490738034744195449649919317379948061564409597971731709695996546422153001540484419341786401911744589665928255595143632420443158458469380072201867211037089757910232956410821288466503657993216474515478419162452286004249041641347749854375593262842653385398443417577227593765018553466392221974604453232795878843562480627963961) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G018082FS48.v.lo = N3.frac (-264198275069) (1099511627776) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G018082FS48.v.hi = N3.frac (-264198274993) (1099511627776) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G018082FS48.d.lo = N3.frac (173654584527) (1099511627776) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G018082FS48.d.hi = N3.frac (43413646349) (274877906944) := by simp only [q11LiteralS005G018082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G018082P00.g.lo = N3.frac (870800999) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G018082P00.g.hi = N3.frac (870801001) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G018082P00.l.lo = N3.frac (57858643959) (2199023255552) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G018082P00.l.hi = N3.frac (57858643961) (2199023255552) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G018082P00.a.lo = N3.frac (16767650811) (68719476736) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G018082P00.a.hi = N3.frac (134141206489) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G018082PE.getD 0 dflt).g.lo = q11EdgeS005G018082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G018082PE.getD 0 dflt).g.lo = N3.frac (870800999) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G018082PE.getD 0 dflt).g.hi = q11EdgeS005G018082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G018082PE.getD 0 dflt).g.hi = N3.frac (870801001) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G018082PE.getD 0 dflt).l.lo = q11EdgeS005G018082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G018082PE.getD 0 dflt).l.lo = N3.frac (57858643959) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G018082PE.getD 0 dflt).l.hi = q11EdgeS005G018082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G018082PE.getD 0 dflt).l.hi = N3.frac (57858643961) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G018082PE.getD 0 dflt).a.lo = q11EdgeS005G018082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G018082PE.getD 0 dflt).a.lo = N3.frac (16767650811) (68719476736) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G018082PE.getD 0 dflt).a.hi = q11EdgeS005G018082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G018082PE.getD 0 dflt).a.hi = N3.frac (134141206489) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-4386622898298600000 : Int) * 1 < (0 : Int) * 3943981207934963641 := by decide +kernel
  have hBridge38 : q11EdgeS005G018082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-4386622898298600000 : Int) * (57858643961 : Int) * (135514162432953956264352677888 : Int) = (-3965688319747322032261790625 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) = N3.frac (-3965688319747322032261790625) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-4386622898298600000 : Int) * (57858643959 : Int) * (135514162432953956264352677888 : Int) = (-3965688319610240066689959375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) = N3.frac (-3965688319610240066689959375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (788796241586992728200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-445171696617106673789 : Int) * 1 < (0 : Int) * 788796241586992728200 := by decide +kernel
  have hBridge52 : q11EdgeS005G018082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-445171696617106673789 : Int) * (134141206489 : Int) * (433645319785452660045928569241600 : Int) = (-59715868478973769098470213016821 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi) = N3.frac (-59715868478973769098470213016821) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (54205664973181582505741071155200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-445171696617106673789 : Int) * (16767650811 : Int) * (54205664973181582505741071155200 : Int) = (-7464483559816074675231638292879 : Int) * 788796241586992728200 * 68719476736 := by decide +kernel
  have hBridge62 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo) = N3.frac (-7464483559816074675231638292879) (54205664973181582505741071155200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-3965688319747322032261790625 : Int) * 433645319785452660045928569241600 + (-59715868478973769098470213016821 : Int) * 135514162432953956264352677888) * (433645319785452660045928569241600 : Int) = (-72406071102165199601707943016821 : Int) * 135514162432953956264352677888 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) = N3.frac (-72406071102165199601707943016821) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (54205664973181582505741071155200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (54205664973181582505741071155200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-3965688319610240066689959375 : Int) * 54205664973181582505741071155200 + (-7464483559816074675231638292879 : Int) * 135514162432953956264352677888) * (54205664973181582505741071155200 : Int) = (-9050758887660170701907622042879 : Int) * 135514162432953956264352677888 * 54205664973181582505741071155200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) = N3.frac (-9050758887660170701907622042879) (54205664973181582505741071155200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G018082P01.g.lo = N3.frac (-166018523) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G018082P01.g.hi = N3.frac (-20752315) (137438953472) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G018082P01.l.lo = N3.frac (4189203095) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G018082P01.l.hi = N3.frac (523650387) (137438953472) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G018082P01.a.lo = N3.frac (135096236731) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G018082P01.a.hi = N3.frac (135096236733) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G018082PE.getD 1 dflt).g.lo = q11EdgeS005G018082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G018082PE.getD 1 dflt).g.lo = N3.frac (-166018523) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G018082PE.getD 1 dflt).g.hi = q11EdgeS005G018082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G018082PE.getD 1 dflt).g.hi = N3.frac (-20752315) (137438953472) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G018082PE.getD 1 dflt).l.lo = q11EdgeS005G018082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G018082PE.getD 1 dflt).l.lo = N3.frac (4189203095) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G018082PE.getD 1 dflt).l.hi = q11EdgeS005G018082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G018082PE.getD 1 dflt).l.hi = N3.frac (523650387) (137438953472) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G018082PE.getD 1 dflt).a.lo = q11EdgeS005G018082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G018082PE.getD 1 dflt).a.lo = N3.frac (135096236731) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G018082PE.getD 1 dflt).a.hi = q11EdgeS005G018082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G018082PE.getD 1 dflt).a.hi = N3.frac (135096236733) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-4386622898298600000 : Int) * (523650387 : Int) * (8469635152059622266522042368 : Int) = (-35891512161205055180596875 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge95 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) = N3.frac (-35891512161205055180596875) (8469635152059622266522042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-4386622898298600000 : Int) * (4189203095 : Int) * (67757081216476978132176338944 : Int) = (-287132097221099458658859375 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) = N3.frac (-287132097221099458658859375) (67757081216476978132176338944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-445171696617106673789 : Int) * (135096236733 : Int) * (867290639570905320091857138483200 : Int) = (-60141020913015898459712950091337 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi) = N3.frac (-60141020913015898459712950091337) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-445171696617106673789 : Int) * (135096236731 : Int) * (867290639570905320091857138483200 : Int) = (-60141020912125555066478736743759 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo) = N3.frac (-60141020912125555066478736743759) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-35891512161205055180596875 : Int) * 867290639570905320091857138483200 + (-60141020913015898459712950091337 : Int) * 8469635152059622266522042368) * (867290639570905320091857138483200 : Int) = (-63816311758323296110206070091337 : Int) * 8469635152059622266522042368 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) = N3.frac (-63816311758323296110206070091337) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-287132097221099458658859375 : Int) * 867290639570905320091857138483200 + (-60141020912125555066478736743759 : Int) * 67757081216476978132176338944) * (867290639570905320091857138483200 : Int) = (-63816311756555628137312136743759 : Int) * 67757081216476978132176338944 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) = N3.frac (-63816311756555628137312136743759) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G018082P02.g.lo = N3.frac (8144621) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G018082P02.g.hi = N3.frac (509039) (68719476736) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G018082P02.l.lo = N3.frac (-8258403311) (2199023255552) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G018082P02.l.hi = N3.frac (-8258403309) (2199023255552) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G018082P02.a.lo = N3.frac (-2176130735) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G018082P02.a.hi = N3.frac (-2176130733) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G018082PE.getD 2 dflt).g.lo = q11EdgeS005G018082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G018082PE.getD 2 dflt).g.lo = N3.frac (8144621) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G018082PE.getD 2 dflt).g.hi = q11EdgeS005G018082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G018082PE.getD 2 dflt).g.hi = N3.frac (509039) (68719476736) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G018082PE.getD 2 dflt).l.lo = q11EdgeS005G018082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G018082PE.getD 2 dflt).l.lo = N3.frac (-8258403311) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G018082PE.getD 2 dflt).l.hi = q11EdgeS005G018082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G018082PE.getD 2 dflt).l.hi = N3.frac (-8258403309) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G018082PE.getD 2 dflt).a.lo = q11EdgeS005G018082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G018082PE.getD 2 dflt).a.lo = N3.frac (-2176130735) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G018082PE.getD 2 dflt).a.hi = q11EdgeS005G018082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G018082PE.getD 2 dflt).a.hi = N3.frac (-2176130733) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-4386622898298600000 : Int) * (-8258403309 : Int) * (135514162432953956264352677888 : Int) = (566039079041317636094803125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) = N3.frac (566039079041317636094803125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-4386622898298600000 : Int) * (-8258403311 : Int) * (135514162432953956264352677888 : Int) = (566039079178399601666634375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) = N3.frac (566039079178399601666634375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-445171696617106673789 : Int) * (-2176130733 : Int) * (867290639570905320091857138483200 : Int) = (968751810470237966371648457337 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi) = N3.frac (968751810470237966371648457337) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-445171696617106673789 : Int) * (-2176130735 : Int) * (173458127914181064018371427696640 : Int) = (193750362272116271921172360983 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo) = N3.frac (193750362272116271921172360983) (173458127914181064018371427696640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((566039079041317636094803125 : Int) * 867290639570905320091857138483200 + (968751810470237966371648457337 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (4591401916334670837378388457337 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) = N3.frac (4591401916334670837378388457337) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((566039079178399601666634375 : Int) * 173458127914181064018371427696640 + (193750362272116271921172360983 : Int) * 135514162432953956264352677888) * (173458127914181064018371427696640 : Int) = (918280383620467762054464360983 : Int) * 135514162432953956264352677888 * 173458127914181064018371427696640 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) = N3.frac (918280383620467762054464360983) (173458127914181064018371427696640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G018082P03.g.lo = N3.frac (18555459) (137438953472) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G018082P03.g.hi = N3.frac (37110919) (274877906944) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G018082P03.l.lo = N3.frac (4726818837) (1099511627776) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G018082P03.l.hi = N3.frac (2363409419) (549755813888) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G018082P03.a.lo = N3.frac (-17422630439) (137438953472) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G018082P03.a.hi = N3.frac (-69690521755) (549755813888) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G018082PE.getD 3 dflt).g.lo = q11EdgeS005G018082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G018082PE.getD 3 dflt).g.lo = N3.frac (18555459) (137438953472) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G018082PE.getD 3 dflt).g.hi = q11EdgeS005G018082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G018082PE.getD 3 dflt).g.hi = N3.frac (37110919) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G018082PE.getD 3 dflt).l.lo = q11EdgeS005G018082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G018082PE.getD 3 dflt).l.lo = N3.frac (4726818837) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G018082PE.getD 3 dflt).l.hi = q11EdgeS005G018082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G018082PE.getD 3 dflt).l.hi = N3.frac (2363409419) (549755813888) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G018082PE.getD 3 dflt).a.lo = q11EdgeS005G018082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G018082PE.getD 3 dflt).a.lo = N3.frac (-17422630439) (137438953472) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G018082PE.getD 3 dflt).a.hi = q11EdgeS005G018082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G018082PE.getD 3 dflt).a.hi = N3.frac (-69690521755) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-4386622898298600000 : Int) * (2363409419 : Int) * (33878540608238489066088169472 : Int) = (-161990404303749848664271875 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge191 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) = N3.frac (-161990404303749848664271875) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-4386622898298600000 : Int) * (4726818837 : Int) * (67757081216476978132176338944 : Int) = (-323980808538958714542628125 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) = N3.frac (-323980808538958714542628125) (67757081216476978132176338944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-445171696617106673789 : Int) * (-69690521755 : Int) * (86729063957090532009185713848320 : Int) = (6204849561560946510969598555939 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi) = N3.frac (6204849561560946510969598555939) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-445171696617106673789 : Int) * (-17422630439 : Int) * (108411329946363165011482142310400 : Int) = (7756061952062476062866274863371 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge206 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo) = N3.frac (7756061952062476062866274863371) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-161990404303749848664271875 : Int) * 86729063957090532009185713848320 + (6204849561560946510969598555939 : Int) * 33878540608238489066088169472) * (86729063957090532009185713848320 : Int) = (5790154126543346898389062555939 : Int) * 33878540608238489066088169472 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) = N3.frac (5790154126543346898389062555939) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-323980808538958714542628125 : Int) * 108411329946363165011482142310400 + (7756061952062476062866274863371 : Int) * 67757081216476978132176338944) * (108411329946363165011482142310400 : Int) = (7237692658400142119598069863371 : Int) * 67757081216476978132176338944 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) = N3.frac (7237692658400142119598069863371) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G018082P04.g.lo = N3.frac (-1857706523) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G018082P04.g.hi = N3.frac (-232213315) (137438953472) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G018082P04.l.lo = N3.frac (59913561095) (2199023255552) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G018082P04.l.hi = N3.frac (59913561097) (2199023255552) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G018082P04.a.lo = N3.frac (-272376843803) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G018082P04.a.hi = N3.frac (-272376843801) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G018082PE.getD 4 dflt).g.lo = q11EdgeS005G018082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G018082PE.getD 4 dflt).g.lo = N3.frac (-1857706523) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G018082PE.getD 4 dflt).g.hi = q11EdgeS005G018082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G018082PE.getD 4 dflt).g.hi = N3.frac (-232213315) (137438953472) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G018082PE.getD 4 dflt).l.lo = q11EdgeS005G018082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G018082PE.getD 4 dflt).l.lo = N3.frac (59913561095) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G018082PE.getD 4 dflt).l.hi = q11EdgeS005G018082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G018082PE.getD 4 dflt).l.hi = N3.frac (59913561097) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G018082PE.getD 4 dflt).a.lo = q11EdgeS005G018082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G018082PE.getD 4 dflt).a.lo = N3.frac (-272376843803) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G018082PE.getD 4 dflt).a.hi = q11EdgeS005G018082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G018082PE.getD 4 dflt).a.hi = N3.frac (-272376843801) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-4386622898298600000 : Int) * (59913561097 : Int) * (135514162432953956264352677888 : Int) = (-4106534359792381069524440625 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) = N3.frac (-4106534359792381069524440625) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-4386622898298600000 : Int) * (59913561095 : Int) * (135514162432953956264352677888 : Int) = (-4106534359655299103952609375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) = N3.frac (-4106534359655299103952609375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-445171696617106673789 : Int) * (-272376843801 : Int) * (867290639570905320091857138483200 : Int) = (121254461674103824591181113831989 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi) = N3.frac (121254461674103824591181113831989) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-445171696617106673789 : Int) * (-272376843803 : Int) * (867290639570905320091857138483200 : Int) = (121254461674994167984415327179567 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo) = N3.frac (121254461674994167984415327179567) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-4106534359792381069524440625 : Int) * 867290639570905320091857138483200 + (121254461674103824591181113831989 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (94972641771432585746224693831989 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) = N3.frac (94972641771432585746224693831989) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-4106534359655299103952609375 : Int) * 867290639570905320091857138483200 + (121254461674994167984415327179567 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (94972641773200253719118627179567 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) = N3.frac (94972641773200253719118627179567) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G018082P05.g.lo = N3.frac (-3967729873) (549755813888) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G018082P05.g.hi = N3.frac (-7935459743) (1099511627776) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G018082P05.l.lo = N3.frac (138866843947) (2199023255552) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G018082P05.l.hi = N3.frac (138866843949) (2199023255552) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G018082P05.a.lo = N3.frac (-99434381517) (274877906944) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G018082P05.a.hi = N3.frac (-198868763033) (549755813888) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G018082PE.getD 5 dflt).g.lo = q11EdgeS005G018082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G018082PE.getD 5 dflt).g.lo = N3.frac (-3967729873) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G018082PE.getD 5 dflt).g.hi = q11EdgeS005G018082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G018082PE.getD 5 dflt).g.hi = N3.frac (-7935459743) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G018082PE.getD 5 dflt).l.lo = q11EdgeS005G018082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G018082PE.getD 5 dflt).l.lo = N3.frac (138866843947) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G018082PE.getD 5 dflt).l.hi = q11EdgeS005G018082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G018082PE.getD 5 dflt).l.hi = N3.frac (138866843949) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G018082PE.getD 5 dflt).a.lo = q11EdgeS005G018082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G018082PE.getD 5 dflt).a.lo = N3.frac (-99434381517) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G018082PE.getD 5 dflt).a.hi = q11EdgeS005G018082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G018082PE.getD 5 dflt).a.hi = N3.frac (-198868763033) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-4386622898298600000 : Int) * (138866843949 : Int) * (135514162432953956264352677888 : Int) = (-9518069960642840371955803125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) = N3.frac (-9518069960642840371955803125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-4386622898298600000 : Int) * (138866843947 : Int) * (135514162432953956264352677888 : Int) = (-9518069960505758406383971875 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) = N3.frac (-9518069960505758406383971875) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-445171696617106673789 : Int) * (-198868763033 : Int) * (433645319785452660045928569241600 : Int) = (88530744643545954843827473242037 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi) = N3.frac (88530744643545954843827473242037) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-445171696617106673789 : Int) * (-99434381517 : Int) * (216822659892726330022964284620800 : Int) = (44265372321995563270222289957913 : Int) * 788796241586992728200 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo) = N3.frac (44265372321995563270222289957913) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-9518069960642840371955803125 : Int) * 433645319785452660045928569241600 + (88530744643545954843827473242037 : Int) * 135514162432953956264352677888) * (433645319785452660045928569241600 : Int) = (58072920769488865653568903242037 : Int) * 135514162432953956264352677888 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) = N3.frac (58072920769488865653568903242037) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-9518069960505758406383971875 : Int) * 216822659892726330022964284620800 + (44265372321995563270222289957913 : Int) * 135514162432953956264352677888) * (216822659892726330022964284620800 : Int) = (29036460385186349820007934957913 : Int) * 135514162432953956264352677888 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) = N3.frac (29036460385186349820007934957913) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G018082P06.g.lo = N3.frac (-4922147777) (274877906944) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G018082P06.g.hi = N3.frac (-19688591105) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G018082P06.l.lo = N3.frac (120245308105) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G018082P06.l.hi = N3.frac (240490616213) (2199023255552) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G018082P06.a.lo = N3.frac (-513177245859) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G018082P06.a.hi = N3.frac (-513177245857) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G018082PE.getD 6 dflt).g.lo = q11EdgeS005G018082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G018082PE.getD 6 dflt).g.lo = N3.frac (-4922147777) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G018082PE.getD 6 dflt).g.hi = q11EdgeS005G018082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G018082PE.getD 6 dflt).g.hi = N3.frac (-19688591105) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G018082PE.getD 6 dflt).l.lo = q11EdgeS005G018082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G018082PE.getD 6 dflt).l.lo = N3.frac (120245308105) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G018082PE.getD 6 dflt).l.hi = q11EdgeS005G018082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G018082PE.getD 6 dflt).l.hi = N3.frac (240490616213) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G018082PE.getD 6 dflt).a.lo = q11EdgeS005G018082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G018082PE.getD 6 dflt).a.lo = N3.frac (-513177245859) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G018082PE.getD 6 dflt).a.hi = q11EdgeS005G018082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G018082PE.getD 6 dflt).a.hi = N3.frac (-513177245857) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-4386622898298600000 : Int) * (240490616213 : Int) * (135514162432953956264352677888 : Int) = (-16483463186029474113675028125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) = N3.frac (-16483463186029474113675028125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-4386622898298600000 : Int) * (120245308105 : Int) * (67757081216476978132176338944 : Int) = (-8241731592911925582658640625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) = N3.frac (-8241731592911925582658640625) (67757081216476978132176338944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-445171696617106673789 : Int) * (-513177245857 : Int) * (867290639570905320091857138483200 : Int) = (228451985203454766727013150742173 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi) = N3.frac (228451985203454766727013150742173) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-445171696617106673789 : Int) * (-513177245859 : Int) * (867290639570905320091857138483200 : Int) = (228451985204345110120247364089751 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo) = N3.frac (228451985204345110120247364089751) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-16483463186029474113675028125 : Int) * 867290639570905320091857138483200 + (228451985203454766727013150742173 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (122957820812866132399492970742173 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) = N3.frac (122957820812866132399492970742173) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-8241731592911925582658640625 : Int) * 867290639570905320091857138483200 + (228451985204345110120247364089751 : Int) * 67757081216476978132176338944) * (867290639570905320091857138483200 : Int) = (122957820815072462662216764089751 : Int) * 67757081216476978132176338944 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) = N3.frac (122957820815072462662216764089751) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G018082P07.g.lo = N3.frac (-38339680881) (1099511627776) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G018082P07.g.hi = N3.frac (-38339680547) (1099511627776) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G018082P07.l.lo = N3.frac (358592754869) (2199023255552) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G018082P07.l.hi = N3.frac (89648188981) (549755813888) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G018082P07.a.lo = N3.frac (-77200614685) (137438953472) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G018082P07.a.hi = N3.frac (-308802458739) (549755813888) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G018082PE.getD 7 dflt).g.lo = q11EdgeS005G018082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G018082PE.getD 7 dflt).g.lo = N3.frac (-38339680881) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G018082PE.getD 7 dflt).g.hi = q11EdgeS005G018082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G018082PE.getD 7 dflt).g.hi = N3.frac (-38339680547) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G018082PE.getD 7 dflt).l.lo = q11EdgeS005G018082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G018082PE.getD 7 dflt).l.lo = N3.frac (358592754869) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G018082PE.getD 7 dflt).l.hi = q11EdgeS005G018082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G018082PE.getD 7 dflt).l.hi = N3.frac (89648188981) (549755813888) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G018082PE.getD 7 dflt).a.lo = q11EdgeS005G018082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G018082PE.getD 7 dflt).a.lo = N3.frac (-77200614685) (137438953472) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G018082PE.getD 7 dflt).a.hi = q11EdgeS005G018082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G018082PE.getD 7 dflt).a.hi = N3.frac (-308802458739) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-4386622898298600000 : Int) * (89648188981 : Int) * (33878540608238489066088169472 : Int) = (-6144574977735231815120728125 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge383 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) = N3.frac (-6144574977735231815120728125) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-4386622898298600000 : Int) * (358592754869 : Int) * (135514162432953956264352677888 : Int) = (-24578299838630190421341928125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) = N3.frac (-24578299838630190421341928125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-445171696617106673789 : Int) * (-308802458739 : Int) * (433645319785452660045928569241600 : Int) = (137470114476374709514289205292071 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi) = N3.frac (137470114476374709514289205292071) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (21682265989272633002296428462080 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-445171696617106673789 : Int) * (-77200614685 : Int) * (21682265989272633002296428462080 : Int) = (6873505723840994060545315598293 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge398 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo) = N3.frac (6873505723840994060545315598293) (21682265989272633002296428462080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-6144574977735231815120728125 : Int) * 433645319785452660045928569241600 + (137470114476374709514289205292071 : Int) * 33878540608238489066088169472) * (433645319785452660045928569241600 : Int) = (58819554761363742280743885292071 : Int) * 33878540608238489066088169472 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) = N3.frac (58819554761363742280743885292071) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (21682265989272633002296428462080 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (21682265989272633002296428462080 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-24578299838630190421341928125 : Int) * 21682265989272633002296428462080 + (6873505723840994060545315598293 : Int) * 135514162432953956264352677888) * (21682265989272633002296428462080 : Int) = (2940977749660163593130607098293 : Int) * 135514162432953956264352677888 * 21682265989272633002296428462080 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) = N3.frac (2940977749660163593130607098293) (21682265989272633002296428462080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G018082P08.g.lo = N3.frac (-8092157589) (137438953472) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G018082P08.g.hi = N3.frac (-32368630353) (549755813888) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G018082P08.l.lo = N3.frac (487508913409) (2199023255552) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G018082P08.l.hi = N3.frac (487508913419) (2199023255552) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G018082P08.a.lo = N3.frac (-88863584329) (137438953472) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G018082P08.a.hi = N3.frac (-355454337315) (549755813888) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G018082PE.getD 8 dflt).g.lo = q11EdgeS005G018082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G018082PE.getD 8 dflt).g.lo = N3.frac (-8092157589) (137438953472) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G018082PE.getD 8 dflt).g.hi = q11EdgeS005G018082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G018082PE.getD 8 dflt).g.hi = N3.frac (-32368630353) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G018082PE.getD 8 dflt).l.lo = q11EdgeS005G018082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G018082PE.getD 8 dflt).l.lo = N3.frac (487508913409) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G018082PE.getD 8 dflt).l.hi = q11EdgeS005G018082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G018082PE.getD 8 dflt).l.hi = N3.frac (487508913419) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G018082PE.getD 8 dflt).a.lo = q11EdgeS005G018082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G018082PE.getD 8 dflt).a.lo = N3.frac (-88863584329) (137438953472) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G018082PE.getD 8 dflt).a.hi = q11EdgeS005G018082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G018082PE.getD 8 dflt).a.hi = N3.frac (-355454337315) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-4386622898298600000 : Int) * (487508913419 : Int) * (135514162432953956264352677888 : Int) = (-33414340042632109840764271875 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) = N3.frac (-33414340042632109840764271875) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-4386622898298600000 : Int) * (487508913409 : Int) * (135514162432953956264352677888 : Int) = (-33414340041946700012905115625 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) = N3.frac (-33414340041946700012905115625) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-445171696617106673789 : Int) * (-355454337315 : Int) * (86729063957090532009185713848320 : Int) = (31647642082485576004866575027307 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi) = N3.frac (31647642082485576004866575027307) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-445171696617106673789 : Int) * (-88863584329 : Int) * (108411329946363165011482142310400 : Int) = (39559552603218262930237495452581 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge446 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo) = N3.frac (39559552603218262930237495452581) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-33414340042632109840764271875 : Int) * 86729063957090532009185713848320 + (31647642082485576004866575027307 : Int) * 135514162432953956264352677888) * (86729063957090532009185713848320 : Int) = (10262464455201025706777441027307 : Int) * 135514162432953956264352677888 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi)) = N3.frac (10262464455201025706777441027307) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-33414340041946700012905115625 : Int) * 108411329946363165011482142310400 + (39559552603218262930237495452581 : Int) * 135514162432953956264352677888) * (108411329946363165011482142310400 : Int) = (12828080569660902919913402952581 : Int) * 135514162432953956264352677888 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo)) = N3.frac (12828080569660902919913402952581) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G018082F00.g.lo = N3.frac (35278928093) (274877906944) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G018082F00.g.hi = N3.frac (141115712377) (1099511627776) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G018082F00.l.lo = N3.frac (755823666437) (2199023255552) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G018082F00.l.hi = N3.frac (755823666439) (2199023255552) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G018082F00.a.lo = N3.frac (864535033941) (1099511627776) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G018082F00.a.hi = N3.frac (108066879243) (137438953472) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G018082FE.getD 0 dflt).g.lo = q11EdgeS005G018082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G018082FE.getD 0 dflt).g.lo = N3.frac (35278928093) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G018082FE.getD 0 dflt).g.hi = q11EdgeS005G018082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G018082FE.getD 0 dflt).g.hi = N3.frac (141115712377) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G018082FE.getD 0 dflt).l.lo = q11EdgeS005G018082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G018082FE.getD 0 dflt).l.lo = N3.frac (755823666437) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G018082FE.getD 0 dflt).l.hi = q11EdgeS005G018082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G018082FE.getD 0 dflt).l.hi = N3.frac (755823666439) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G018082FE.getD 0 dflt).a.lo = q11EdgeS005G018082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G018082FE.getD 0 dflt).a.lo = N3.frac (864535033941) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G018082FE.getD 0 dflt).a.hi = q11EdgeS005G018082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G018082FE.getD 0 dflt).a.hi = N3.frac (108066879243) (137438953472) := hBridge473.trans hBridge462
  have hInt475 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-4386622898298600000 : Int) * (755823666439 : Int) * (135514162432953956264352677888 : Int) = (-51804896910583132297198209375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) = N3.frac (-51804896910583132297198209375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-4386622898298600000 : Int) * (755823666437 : Int) * (135514162432953956264352677888 : Int) = (-51804896910446050331626378125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) = N3.frac (-51804896910446050331626378125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-445171696617106673789 : Int) * (108066879243 : Int) * (108411329946363165011482142310400 : Int) = (-48108315980722298524405256261727 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge489 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi) = N3.frac (-48108315980722298524405256261727) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-445171696617106673789 : Int) * (864535033941 : Int) * (867290639570905320091857138483200 : Int) = (-384866527844442873105390730072449 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo) = N3.frac (-384866527844442873105390730072449) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-51804896910583132297198209375 : Int) * 108411329946363165011482142310400 + (-48108315980722298524405256261727 : Int) * 135514162432953956264352677888) * (108411329946363165011482142310400 : Int) = (-89552233509188804362163823761727 : Int) * 135514162432953956264352677888 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) = N3.frac (-89552233509188804362163823761727) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-51804896910446050331626378125 : Int) * 867290639570905320091857138483200 + (-384866527844442873105390730072449 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (-716417868071297595227799550072449 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) = N3.frac (-716417868071297595227799550072449) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G018082F01.g.lo = N3.frac (195396167019) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G018082F01.g.hi = N3.frac (390792334041) (549755813888) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G018082F01.l.lo = N3.frac (220776327793) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G018082F01.l.hi = N3.frac (1766210622347) (2199023255552) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G018082F01.a.lo = N3.frac (304635152257) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G018082F01.a.hi = N3.frac (609270304515) (549755813888) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G018082FE.getD 1 dflt).g.lo = q11EdgeS005G018082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G018082FE.getD 1 dflt).g.lo = N3.frac (195396167019) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G018082FE.getD 1 dflt).g.hi = q11EdgeS005G018082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G018082FE.getD 1 dflt).g.hi = N3.frac (390792334041) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G018082FE.getD 1 dflt).l.lo = q11EdgeS005G018082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G018082FE.getD 1 dflt).l.lo = N3.frac (220776327793) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G018082FE.getD 1 dflt).l.hi = q11EdgeS005G018082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G018082FE.getD 1 dflt).l.hi = N3.frac (1766210622347) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G018082FE.getD 1 dflt).a.lo = q11EdgeS005G018082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G018082FE.getD 1 dflt).a.lo = N3.frac (304635152257) (274877906944) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G018082FE.getD 1 dflt).a.hi = q11EdgeS005G018082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G018082FE.getD 1 dflt).a.hi = N3.frac (609270304515) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-4386622898298600000 : Int) * (1766210622347 : Int) * (135514162432953956264352677888 : Int) = (-121057811862587049897481471875 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) = N3.frac (-121057811862587049897481471875) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-4386622898298600000 : Int) * (220776327793 : Int) * (16939270304119244533044084736 : Int) = (-15132226482797678368640465625 : Int) * 3943981207934963641 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) = N3.frac (-15132226482797678368640465625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-445171696617106673789 : Int) * (609270304515 : Int) * (86729063957090532009185713848320 : Int) = (-54245979031872755699532559771467 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi) = N3.frac (-54245979031872755699532559771467) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-445171696617106673789 : Int) * (304635152257 : Int) * (216822659892726330022964284620800 : Int) = (-135614947579459303400522846091773 : Int) * 788796241586992728200 * 274877906944 := by decide +kernel
  have hBridge542 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo) = N3.frac (-135614947579459303400522846091773) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-121057811862587049897481471875 : Int) * 86729063957090532009185713848320 + (-54245979031872755699532559771467 : Int) * 135514162432953956264352677888) * (86729063957090532009185713848320 : Int) = (-131722978623928467633920701771467 : Int) * 135514162432953956264352677888 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) = N3.frac (-131722978623928467633920701771467) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-15132226482797678368640465625 : Int) * 216822659892726330022964284620800 + (-135614947579459303400522846091773 : Int) * 16939270304119244533044084736) * (216822659892726330022964284620800 : Int) = (-329307446559269586519120806091773 : Int) * 16939270304119244533044084736 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) = N3.frac (-329307446559269586519120806091773) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G018082F02.g.lo = N3.frac (1864736686521) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G018082F02.g.hi = N3.frac (932368343265) (549755813888) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G018082F02.l.lo = N3.frac (2529593500439) (2199023255552) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G018082F02.l.hi = N3.frac (2529593500443) (2199023255552) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G018082F02.a.lo = N3.frac (1374361620939) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G018082F02.a.hi = N3.frac (1374361620941) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G018082FE.getD 2 dflt).g.lo = q11EdgeS005G018082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G018082FE.getD 2 dflt).g.lo = N3.frac (1864736686521) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G018082FE.getD 2 dflt).g.hi = q11EdgeS005G018082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G018082FE.getD 2 dflt).g.hi = N3.frac (932368343265) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G018082FE.getD 2 dflt).l.lo = q11EdgeS005G018082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G018082FE.getD 2 dflt).l.lo = N3.frac (2529593500439) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G018082FE.getD 2 dflt).l.hi = q11EdgeS005G018082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G018082FE.getD 2 dflt).l.hi = N3.frac (2529593500443) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G018082FE.getD 2 dflt).a.lo = q11EdgeS005G018082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G018082FE.getD 2 dflt).a.lo = N3.frac (1374361620939) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G018082FE.getD 2 dflt).a.hi = q11EdgeS005G018082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G018082FE.getD 2 dflt).a.hi = N3.frac (1374361620941) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-4386622898298600000 : Int) * (2529593500443 : Int) * (135514162432953956264352677888 : Int) = (-173380824569227711922598121875 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) = N3.frac (-173380824569227711922598121875) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-4386622898298600000 : Int) * (2529593500439 : Int) * (135514162432953956264352677888 : Int) = (-173380824568953547991454459375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) = N3.frac (-173380824568953547991454459375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-445171696617106673789 : Int) * (1374361620941 : Int) * (867290639570905320091857138483200 : Int) = (-611826894559741814418158958215449 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi) = N3.frac (-611826894559741814418158958215449) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-445171696617106673789 : Int) * (1374361620939 : Int) * (867290639570905320091857138483200 : Int) = (-611826894558851471024924744867871 : Int) * 788796241586992728200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo) = N3.frac (-611826894558851471024924744867871) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-173380824569227711922598121875 : Int) * 867290639570905320091857138483200 + (-611826894559741814418158958215449 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (-1721464171802799170722786938215449 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) = N3.frac (-1721464171802799170722786938215449) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-173380824568953547991454459375 : Int) * 867290639570905320091857138483200 + (-611826894558851471024924744867871 : Int) * 135514162432953956264352677888) * (867290639570905320091857138483200 : Int) = (-1721464171800154178170233284867871 : Int) * 135514162432953956264352677888 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) = N3.frac (-1721464171800154178170233284867871) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G018082F03.g.lo = N3.frac (3281468309091) (1099511627776) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G018082F03.g.hi = N3.frac (1640734154549) (549755813888) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G018082F03.l.lo = N3.frac (3113645795077) (2199023255552) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G018082F03.l.hi = N3.frac (3113645795079) (2199023255552) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G018082F03.a.lo = N3.frac (45581101451) (34359738368) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G018082F03.a.hi = N3.frac (729297623217) (549755813888) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G018082FE.getD 3 dflt).g.lo = q11EdgeS005G018082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G018082FE.getD 3 dflt).g.lo = N3.frac (3281468309091) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G018082FE.getD 3 dflt).g.hi = q11EdgeS005G018082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G018082FE.getD 3 dflt).g.hi = N3.frac (1640734154549) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G018082FE.getD 3 dflt).l.lo = q11EdgeS005G018082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G018082FE.getD 3 dflt).l.lo = N3.frac (3113645795077) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G018082FE.getD 3 dflt).l.hi = q11EdgeS005G018082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G018082FE.getD 3 dflt).l.hi = N3.frac (3113645795079) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G018082FE.getD 3 dflt).a.lo = q11EdgeS005G018082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G018082FE.getD 3 dflt).a.lo = N3.frac (45581101451) (34359738368) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G018082FE.getD 3 dflt).a.hi = q11EdgeS005G018082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G018082FE.getD 3 dflt).a.hi = N3.frac (729297623217) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-4386622898298600000 : Int) * (3113645795079 : Int) * (135514162432953956264352677888 : Int) = (-213412342841948308646134209375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) = N3.frac (-213412342841948308646134209375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-4386622898298600000 : Int) * (3113645795077 : Int) * (135514162432953956264352677888 : Int) = (-213412342841811226680562378125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) = N3.frac (-213412342841811226680562378125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-445171696617106673789 : Int) * (729297623217 : Int) * (433645319785452660045928569241600 : Int) = (-324662660266335296497666251759213 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi) = N3.frac (-324662660266335296497666251759213) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (27102832486590791252870535577600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-445171696617106673789 : Int) * (45581101451 : Int) * (27102832486590791252870535577600 : Int) = (-20291416266618132800065571567839 : Int) * 788796241586992728200 * 34359738368 := by decide +kernel
  have hBridge638 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo) = N3.frac (-20291416266618132800065571567839) (27102832486590791252870535577600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-213412342841948308646134209375 : Int) * 433645319785452660045928569241600 + (-324662660266335296497666251759213 : Int) * 135514162432953956264352677888) * (433645319785452660045928569241600 : Int) = (-1007582157360569884165295721759213 : Int) * 135514162432953956264352677888 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) = N3.frac (-1007582157360569884165295721759213) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (27102832486590791252870535577600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (27102832486590791252870535577600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-213412342841811226680562378125 : Int) * 27102832486590791252870535577600 + (-20291416266618132800065571567839 : Int) * 135514162432953956264352677888) * (27102832486590791252870535577600 : Int) = (-62973884834980378136178047192839 : Int) * 135514162432953956264352677888 * 27102832486590791252870535577600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) = N3.frac (-62973884834980378136178047192839) (27102832486590791252870535577600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G018082F04.g.lo = N3.frac (4959103688955) (1099511627776) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G018082F04.g.hi = N3.frac (4959103688965) (1099511627776) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G018082F04.l.lo = N3.frac (895291037343) (549755813888) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G018082F04.l.hi = N3.frac (3581164149375) (2199023255552) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G018082F04.a.lo = N3.frac (755390050723) (549755813888) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G018082F04.a.hi = N3.frac (188847512681) (137438953472) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G018082FE.getD 4 dflt).g.lo = q11EdgeS005G018082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G018082FE.getD 4 dflt).g.lo = N3.frac (4959103688955) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G018082FE.getD 4 dflt).g.hi = q11EdgeS005G018082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G018082FE.getD 4 dflt).g.hi = N3.frac (4959103688965) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G018082FE.getD 4 dflt).l.lo = q11EdgeS005G018082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G018082FE.getD 4 dflt).l.lo = N3.frac (895291037343) (549755813888) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G018082FE.getD 4 dflt).l.hi = q11EdgeS005G018082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G018082FE.getD 4 dflt).l.hi = N3.frac (3581164149375) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G018082FE.getD 4 dflt).a.lo = q11EdgeS005G018082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G018082FE.getD 4 dflt).a.lo = N3.frac (755390050723) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G018082FE.getD 4 dflt).a.hi = q11EdgeS005G018082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G018082FE.getD 4 dflt).a.hi = N3.frac (188847512681) (137438953472) := hBridge665.trans hBridge654
  have hInt667 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-4386622898298600000 : Int) * (3581164149375 : Int) * (135514162432953956264352677888 : Int) = (-245456510315850046933646484375 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) = N3.frac (-245456510315850046933646484375) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-4386622898298600000 : Int) * (895291037343 : Int) * (33878540608238489066088169472 : Int) = (-61364127578911105996322184375 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge676 : (q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) = N3.frac (-61364127578911105996322184375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-445171696617106673789 : Int) * (188847512681 : Int) * (108411329946363165011482142310400 : Int) = (-84069567622121337379897907818309 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge681 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi) = N3.frac (-84069567622121337379897907818309) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-445171696617106673789 : Int) * (755390050723 : Int) * (433645319785452660045928569241600 : Int) = (-336278270488040177822974524599447 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo) = N3.frac (-336278270488040177822974524599447) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-245456510315850046933646484375 : Int) * 108411329946363165011482142310400 + (-84069567622121337379897907818309 : Int) * 135514162432953956264352677888) * (108411329946363165011482142310400 : Int) = (-280434775874801374926815095318309 : Int) * 135514162432953956264352677888 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) = N3.frac (-280434775874801374926815095318309) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-61364127578911105996322184375 : Int) * 433645319785452660045928569241600 + (-336278270488040177822974524599447 : Int) * 33878540608238489066088169472) * (433645319785452660045928569241600 : Int) = (-1121739103498102334575898484599447 : Int) * 33878540608238489066088169472 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) = N3.frac (-1121739103498102334575898484599447) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G018082E0.g.lo = N3.frac (19217844585) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G018082E0.g.hi = N3.frac (19217844589) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G018082E0.l.lo = N3.frac (118500483889) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G018082E0.l.hi = N3.frac (237000967781) (2199023255552) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G018082E0.a.lo = N3.frac (254850338867) (549755813888) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G018082E0.a.hi = N3.frac (63712584717) (137438953472) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-4386622898298600000 : Int) * (237000967781 : Int) * (135514162432953956264352677888 : Int) = (-16244279252922864661209478125 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) = N3.frac (-16244279252922864661209478125) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-4386622898298600000 : Int) * (118500483889 : Int) * (67757081216476978132176338944 : Int) = (-8122139626358620856425865625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) = N3.frac (-8122139626358620856425865625) (67757081216476978132176338944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-445171696617106673789 : Int) * (63712584717 : Int) * (108411329946363165011482142310400 : Int) = (-28363039434328031265207745882713 : Int) * 788796241586992728200 * 137438953472 := by decide +kernel
  have hBridge717 : (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi) = N3.frac (-28363039434328031265207745882713) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-445171696617106673789 : Int) * (254850338867 : Int) * (433645319785452660045928569241600 : Int) = (-113452157736866953364213876857063 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo) = N3.frac (-113452157736866953364213876857063) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-16244279252922864661209478125 : Int) * 108411329946363165011482142310400 + (-28363039434328031265207745882713 : Int) * 135514162432953956264352677888) * (108411329946363165011482142310400 : Int) = (-41358462836666322994175328382713 : Int) * 135514162432953956264352677888 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) = N3.frac (-41358462836666322994175328382713) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (67757081216476978132176338944 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-8122139626358620856425865625 : Int) * 433645319785452660045928569241600 + (-113452157736866953364213876857063 : Int) * 67757081216476978132176338944) * (433645319785452660045928569241600 : Int) = (-165433851345562126845339416857063 : Int) * 67757081216476978132176338944 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) = N3.frac (-165433851345562126845339416857063) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G018082E2.g.lo = N3.frac (-400504251289) (1099511627776) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G018082E2.g.hi = N3.frac (-100126062821) (274877906944) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G018082E2.l.lo = N3.frac (1295414422649) (2199023255552) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G018082E2.l.hi = N3.frac (323853605663) (549755813888) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G018082E2.a.lo = N3.frac (-270791004669) (274877906944) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G018082E2.a.hi = N3.frac (-541582009337) (549755813888) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-4386622898298600000 : Int) * (323853605663 : Int) * (33878540608238489066088169472 : Int) = (-22197244410904389969140184375 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) = N3.frac (-22197244410904389969140184375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-4386622898298600000 : Int) * (1295414422649 : Int) * (135514162432953956264352677888 : Int) = (-88788977643411936928202990625 : Int) * 3943981207934963641 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) = N3.frac (-88788977643411936928202990625) (135514162432953956264352677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-445171696617106673789 : Int) * (-541582009337 : Int) * (433645319785452660045928569241600 : Int) = (241096981953853997917919211167893 : Int) * 788796241586992728200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi) = N3.frac (241096981953853997917919211167893) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (788796241586992728200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-445171696617106673789 : Int) * (-270791004669 : Int) * (216822659892726330022964284620800 : Int) = (120548490977149584807268158920841 : Int) * 788796241586992728200 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo) = N3.frac (120548490977149584807268158920841) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-22197244410904389969140184375 : Int) * 433645319785452660045928569241600 + (241096981953853997917919211167893 : Int) * 33878540608238489066088169472) * (433645319785452660045928569241600 : Int) = (-43027746505722193687075148832107 : Int) * 33878540608238489066088169472 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)) = N3.frac (-43027746505722193687075148832107) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (135514162432953956264352677888 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-88788977643411936928202990625 : Int) * 216822659892726330022964284620800 + (120548490977149584807268158920841 : Int) * 135514162432953956264352677888) * (216822659892726330022964284620800 : Int) = (-21513873252309514277856626079159 : Int) * 135514162432953956264352677888 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)) = N3.frac (-21513873252309514277856626079159) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-72406071102165199601707943016821 : Int) * 867290639570905320091857138483200 - (-63816311756555628137312136743759 : Int) * 433645319785452660045928569241600) * (867290639570905320091857138483200 : Int) = (-80995830447774771066103749289883 : Int) * 433645319785452660045928569241600 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))) = N3.frac (-80995830447774771066103749289883) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (54205664973181582505741071155200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-9050758887660170701907622042879 : Int) * 867290639570905320091857138483200 - (-63816311758323296110206070091337 : Int) * 54205664973181582505741071155200) * (867290639570905320091857138483200 : Int) = (-80995830444239435120315882594727 : Int) * 54205664973181582505741071155200 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))) = N3.frac (-80995830444239435120315882594727) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-80995830447774771066103749289883 : Int) * (81308497459772373758611606732800000000000000 : Int) = (-566970813134423397462726245029181 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)))) = N3.frac (-566970813134423397462726245029181) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-80995830444239435120315882594727 : Int) * (27102832486590791252870535577600000000000000 : Int) = (-188990271036558681947403726054363 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)))) = N3.frac (-188990271036558681947403726054363) (27102832486590791252870535577600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 81308497459772373758611606732800000000000000 + (-566970813134423397462726245029181 : Int) * 1) * (81308497459772373758611606732800000000000000 : Int) = (-566970813134423397462726245029181 : Int) * 1 * 81308497459772373758611606732800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) = N3.frac (-566970813134423397462726245029181) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 27102832486590791252870535577600000000000000 + (-188990271036558681947403726054363 : Int) * 1) * (27102832486590791252870535577600000000000000 : Int) = (-188990271036558681947403726054363 : Int) * 1 * 27102832486590791252870535577600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) = N3.frac (-188990271036558681947403726054363) (27102832486590791252870535577600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-63816311758323296110206070091337 : Int) * 173458127914181064018371427696640 - (918280383620467762054464360983 : Int) * 867290639570905320091857138483200) * (216822659892726330022964284620800 : Int) = (-17101928419106408730119597974063 : Int) * 867290639570905320091857138483200 * 173458127914181064018371427696640 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))) = N3.frac (-17101928419106408730119597974063) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-63816311756555628137312136743759 : Int) * 867290639570905320091857138483200 - (4591401916334670837378388457337 : Int) * 867290639570905320091857138483200) * (108411329946363165011482142310400 : Int) = (-8550964209111287371836315650137 : Int) * 867290639570905320091857138483200 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))) = N3.frac (-8550964209111287371836315650137) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-17101928419106408730119597974063 : Int) * (1 : Int) = (0 : Int) * 1 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-8550964209111287371836315650137 : Int) * (1 : Int) = (0 : Int) * 1 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-566970813134423397462726245029181 : Int) * 1 + (0 : Int) * 81308497459772373758611606732800000000000000) * (81308497459772373758611606732800000000000000 : Int) = (-566970813134423397462726245029181 : Int) * 81308497459772373758611606732800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) = N3.frac (-566970813134423397462726245029181) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-188990271036558681947403726054363 : Int) * 1 + (0 : Int) * 27102832486590791252870535577600000000000000) * (27102832486590791252870535577600000000000000 : Int) = (-188990271036558681947403726054363 : Int) * 27102832486590791252870535577600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) = N3.frac (-188990271036558681947403726054363) (27102832486590791252870535577600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((4591401916334670837378388457337 : Int) * 108411329946363165011482142310400 - (7237692658400142119598069863371 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (-53310139350866466119406170449631 : Int) * 867290639570905320091857138483200 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))) = N3.frac (-53310139350866466119406170449631) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (34691625582836212803674285539328 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((918280383620467762054464360983 : Int) * 86729063957090532009185713848320 - (5790154126543346898389062555939 : Int) * 173458127914181064018371427696640) * (34691625582836212803674285539328 : Int) = (-2132405573893245206944732150179 : Int) * 173458127914181064018371427696640 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))) = N3.frac (-2132405573893245206944732150179) (34691625582836212803674285539328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (13009359593563579801377857077248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-53310139350866466119406170449631 : Int) * (13009359593563579801377857077248000000000000 : Int) = (-229665744685769183657026367560839132642643 : Int) * 15000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)))) = N3.frac (-229665744685769183657026367560839132642643) (13009359593563579801377857077248000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (34691625582836212803674285539328 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (173458127914181064018371427696640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-2132405573893245206944732150179 : Int) * (173458127914181064018371427696640000000000 : Int) = (-3062209928940514410166959867198761656429 : Int) * 15000000000 * 34691625582836212803674285539328 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)))) = N3.frac (-3062209928940514410166959867198761656429) (173458127914181064018371427696640000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (13009359593563579801377857077248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-566970813134423397462726245029181 : Int) * 13009359593563579801377857077248000000000000 + (-229665744685769183657026367560839132642643 : Int) * 81308497459772373758611606732800000000000000) * (108411329946363165011482142310400000000000000 : Int) = (-1913881206470704281321117592957294432060933 : Int) * 81308497459772373758611606732800000000000000 * 13009359593563579801377857077248000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) = N3.frac (-1913881206470704281321117592957294432060933) (108411329946363165011482142310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (173458127914181064018371427696640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-188990271036558681947403726054363 : Int) * 173458127914181064018371427696640000000000 + (-3062209928940514410166959867198761656429 : Int) * 27102832486590791252870535577600000000000000) * (108411329946363165011482142310400000000000000 : Int) = (-1913881206343782590500584644788840939485577 : Int) * 27102832486590791252870535577600000000000000 * 173458127914181064018371427696640000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) = N3.frac (-1913881206343782590500584644788840939485577) (108411329946363165011482142310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((5790154126543346898389062555939 : Int) * 867290639570905320091857138483200 - (94972641773200253719118627179567 : Int) * 86729063957090532009185713848320) * (867290639570905320091857138483200 : Int) = (-37071100507766784735228001620177 : Int) * 86729063957090532009185713848320 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))) = N3.frac (-37071100507766784735228001620177) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((7237692658400142119598069863371 : Int) * 867290639570905320091857138483200 - (94972641771432585746224693831989 : Int) * 108411329946363165011482142310400) * (867290639570905320091857138483200 : Int) = (-37071100504231448789440134925021 : Int) * 108411329946363165011482142310400 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))) = N3.frac (-37071100504231448789440134925021) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-37071100507766784735228001620177 : Int) * (108411329946363165011482142310400000000000000 : Int) = (-2557153818371610291893710357588546054597211 : Int) * 375000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)))) = N3.frac (-2557153818371610291893710357588546054597211) (108411329946363165011482142310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (325233989839089495034446426931200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-37071100504231448789440134925021 : Int) * (325233989839089495034446426931200000000000000 : Int) = (-7671461454383231514790526275840832047150109 : Int) * 375000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)))) = N3.frac (-7671461454383231514790526275840832047150109) (325233989839089495034446426931200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (3387854060823848906608816947200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1913881206470704281321117592957294432060933 : Int) * 108411329946363165011482142310400000000000000 + (-2557153818371610291893710357588546054597211 : Int) * 108411329946363165011482142310400000000000000) * (3387854060823848906608816947200000000000000 : Int) = (-139719844526322330412963373454557515208067 : Int) * 108411329946363165011482142310400000000000000 * 108411329946363165011482142310400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) = N3.frac (-139719844526322330412963373454557515208067) (3387854060823848906608816947200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (108411329946363165011482142310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (325233989839089495034446426931200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (8130849745977237375861160673280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1913881206343782590500584644788840939485577 : Int) * 325233989839089495034446426931200000000000000 + (-7671461454383231514790526275840832047150109 : Int) * 108411329946363165011482142310400000000000000) * (8130849745977237375861160673280000000000000 : Int) = (-335327626835364482157307005255183871640171 : Int) * 108411329946363165011482142310400000000000000 * 325233989839089495034446426931200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) = N3.frac (-335327626835364482157307005255183871640171) (8130849745977237375861160673280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((94972641771432585746224693831989 : Int) * 216822659892726330022964284620800 - (29036460385186349820007934957913 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (-21173199769312813533807045999663 : Int) * 867290639570905320091857138483200 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))) = N3.frac (-21173199769312813533807045999663) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((94972641773200253719118627179567 : Int) * 433645319785452660045928569241600 - (58072920769488865653568903242037 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (-21173199765777477588019179304507 : Int) * 867290639570905320091857138483200 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))) = N3.frac (-21173199765777477588019179304507) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (2168226598927263300229642846208000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-21173199769312813533807045999663 : Int) * (2168226598927263300229642846208000000000000 : Int) = (-36820786098018002694739864253852448248977 : Int) * 7500000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)))) = N3.frac (-36820786098018002694739864253852448248977) (2168226598927263300229642846208000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (6504679796781789900688928538624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-21173199765777477588019179304507 : Int) * (6504679796781789900688928538624000000000000 : Int) = (-110462358275609864063084605195548370953359 : Int) * 7500000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)))) = N3.frac (-110462358275609864063084605195548370953359) (6504679796781789900688928538624000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (3387854060823848906608816947200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (2168226598927263300229642846208000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-139719844526322330412963373454557515208067 : Int) * 2168226598927263300229642846208000000000000 + (-36820786098018002694739864253852448248977 : Int) * 3387854060823848906608816947200000000000000) * (54205664973181582505741071155200000000000000 : Int) = (-3156037164871607353975910581619231449553497 : Int) * 3387854060823848906608816947200000000000000 * 2168226598927263300229642846208000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) = N3.frac (-3156037164871607353975910581619231449553497) (54205664973181582505741071155200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (8130849745977237375861160673280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (6504679796781789900688928538624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (10841132994636316501148214231040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-335327626835364482157307005255183871640171 : Int) * 6504679796781789900688928538624000000000000 + (-110462358275609864063084605195548370953359 : Int) * 8130849745977237375861160673280000000000000) * (10841132994636316501148214231040000000000000 : Int) = (-631207432906502416314883682332825780442493 : Int) * 8130849745977237375861160673280000000000000 * 6504679796781789900688928538624000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) = N3.frac (-631207432906502416314883682332825780442493) (10841132994636316501148214231040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((58072920769488865653568903242037 : Int) * 867290639570905320091857138483200 - (122957820815072462662216764089751 : Int) * 433645319785452660045928569241600) * (867290639570905320091857138483200 : Int) = (-6811979276094731355078957605677 : Int) * 433645319785452660045928569241600 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))) = N3.frac (-6811979276094731355078957605677) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((29036460385186349820007934957913 : Int) * 867290639570905320091857138483200 - (122957820812866132399492970742173 : Int) * 216822659892726330022964284620800) * (867290639570905320091857138483200 : Int) = (-6811979272120733119461230910521 : Int) * 216822659892726330022964284620800 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))) = N3.frac (-6811979272120733119461230910521) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-6811979276094731355078957605677 : Int) * (81308497459772373758611606732800000000000000 : Int) = (-547783280322515265200301556799118346191487 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)))) = N3.frac (-547783280322515265200301556799118346191487) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-6811979272120733119461230910521 : Int) * (81308497459772373758611606732800000000000000 : Int) = (-547783280002947383198381451195417582707651 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)))) = N3.frac (-547783280002947383198381451195417582707651) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (32523398983908949503444642693120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-3156037164871607353975910581619231449553497 : Int) * 81308497459772373758611606732800000000000000 + (-547783280322515265200301556799118346191487 : Int) * 54205664973181582505741071155200000000000000) * (32523398983908949503444642693120000000000000 : Int) = (-2112735611051970518465666971691186208208693 : Int) * 54205664973181582505741071155200000000000000 * 81308497459772373758611606732800000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) = N3.frac (-2112735611051970518465666971691186208208693) (32523398983908949503444642693120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (10841132994636316501148214231040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-631207432906502416314883682332825780442493 : Int) * 81308497459772373758611606732800000000000000 + (-547783280002947383198381451195417582707651 : Int) * 10841132994636316501148214231040000000000000) * (162616994919544747517223213465600000000000000 : Int) = (-10563678053603431011120018137383221872052697 : Int) * 10841132994636316501148214231040000000000000 * 81308497459772373758611606732800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) = N3.frac (-10563678053603431011120018137383221872052697) (162616994919544747517223213465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (21682265989272633002296428462080 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((122957820812866132399492970742173 : Int) * 21682265989272633002296428462080 - (2940977749660163593130607098293 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (5318710826459588674268686810453 : Int) * 867290639570905320091857138483200 * 21682265989272633002296428462080 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))) = N3.frac (5318710826459588674268686810453) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((122957820815072462662216764089751 : Int) * 433645319785452660045928569241600 - (58819554761363742280743885292071 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (5318711292344978100728993505609 : Int) * 867290639570905320091857138483200 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))) = N3.frac (5318711292344978100728993505609) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (5318710826459588674268686810453 : Int) * (81308497459772373758611606732800000000000000 : Int) = (498629139975267727386229799805700063189547 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)))) = N3.frac (498629139975267727386229799805700063189547) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (5318711292344978100728993505609 : Int) * (27102832486590791252870535577600000000000000 : Int) = (166209727884007661883666054350038252164797 : Int) * 93750000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)))) = N3.frac (166209727884007661883666054350038252164797) (27102832486590791252870535577600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (32523398983908949503444642693120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2112735611051970518465666971691186208208693 : Int) * 81308497459772373758611606732800000000000000 + (498629139975267727386229799805700063189547 : Int) * 32523398983908949503444642693120000000000000) * (162616994919544747517223213465600000000000000 : Int) = (-9566419775309317137555875258844530914664371 : Int) * 32523398983908949503444642693120000000000000 * 81308497459772373758611606732800000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) = N3.frac (-9566419775309317137555875258844530914664371) (162616994919544747517223213465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (27102832486590791252870535577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (32523398983908949503444642693120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-10563678053603431011120018137383221872052697 : Int) * 27102832486590791252870535577600000000000000 + (166209727884007661883666054350038252164797 : Int) * 162616994919544747517223213465600000000000000) * (32523398983908949503444642693120000000000000 : Int) = (-1913283937259877007963604362256598471812783 : Int) * 162616994919544747517223213465600000000000000 * 27102832486590791252870535577600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) = N3.frac (-1913283937259877007963604362256598471812783) (32523398983908949503444642693120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((58819554761363742280743885292071 : Int) * 108411329946363165011482142310400 - (12828080569660902919913402952581 : Int) * 433645319785452660045928569241600) * (433645319785452660045928569241600 : Int) = (7507232482720130601090273481747 : Int) * 433645319785452660045928569241600 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) = N3.frac (7507232482720130601090273481747) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (21682265989272633002296428462080 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (17345812791418106401837142769664 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((2940977749660163593130607098293 : Int) * 86729063957090532009185713848320 - (10262464455201025706777441027307 : Int) * 21682265989272633002296428462080) * (17345812791418106401837142769664 : Int) = (300289308687925733148997473173 : Int) * 21682265989272633002296428462080 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) = N3.frac (300289308687925733148997473173) (17345812791418106401837142769664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (7507232482720130601090273481747 : Int) * (40654248729886186879305803366400000000000000 : Int) = (703803045247505011369493008312690976518253 : Int) * 93750000000 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo)))) = N3.frac (703803045247505011369493008312690976518253) (40654248729886186879305803366400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (17345812791418106401837142769664 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (1626169949195447475172232134656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (300289308687925733148997473173 : Int) * (1626169949195447475172232134656000000000000 : Int) = (28152122689192748174030587376819752526827 : Int) * 93750000000 * 17345812791418106401837142769664 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi)))) = N3.frac (28152122689192748174030587376819752526827) (1626169949195447475172232134656000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-9566419775309317137555875258844530914664371 : Int) * 40654248729886186879305803366400000000000000 + (703803045247505011369493008312690976518253 : Int) * 162616994919544747517223213465600000000000000) * (162616994919544747517223213465600000000000000 : Int) = (-6751207594319297092077903225593767008591359 : Int) * 162616994919544747517223213465600000000000000 * 40654248729886186879305803366400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))))) = N3.frac (-6751207594319297092077903225593767008591359) (162616994919544747517223213465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (32523398983908949503444642693120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (1626169949195447475172232134656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (10841132994636316501148214231040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-1913283937259877007963604362256598471812783 : Int) * 1626169949195447475172232134656000000000000 + (28152122689192748174030587376819752526827 : Int) * 32523398983908949503444642693120000000000000) * (10841132994636316501148214231040000000000000 : Int) = (-450080494492007348160997538240067807092081 : Int) * 32523398983908949503444642693120000000000000 * 1626169949195447475172232134656000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))))) = N3.frac (-450080494492007348160997538240067807092081) (10841132994636316501148214231040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-131722978623928467633920701771467 : Int) * 867290639570905320091857138483200 - (-716417868071297595227799550072449 : Int) * 86729063957090532009185713848320) * (867290639570905320091857138483200 : Int) = (-600811918167987081111407467642221 : Int) * 86729063957090532009185713848320 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))) = N3.frac (-600811918167987081111407467642221) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-329307446559269586519120806091773 : Int) * 108411329946363165011482142310400 - (-89552233509188804362163823761727 : Int) * 216822659892726330022964284620800) * (216822659892726330022964284620800 : Int) = (-150202979540891977794793158568319 : Int) * 216822659892726330022964284620800 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))) = N3.frac (-150202979540891977794793158568319) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-600811918167987081111407467642221 : Int) * (54205664973181582505741071155200000000000000 : Int) = (-29221316918961199268984496317459200234978937 : Int) * 187500000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)))) = N3.frac (-29221316918961199268984496317459200234978937) (54205664973181582505741071155200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-150202979540891977794793158568319 : Int) * (40654248729886186879305803366400000000000000 : Int) = (-21915987689059700129782920680268444963200329 : Int) * 187500000000 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)))) = N3.frac (-21915987689059700129782920680268444963200329) (40654248729886186879305803366400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 54205664973181582505741071155200000000000000 + (-29221316918961199268984496317459200234978937 : Int) * 1) * (54205664973181582505741071155200000000000000 : Int) = (-29221316918961199268984496317459200234978937 : Int) * 1 * 54205664973181582505741071155200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) = N3.frac (-29221316918961199268984496317459200234978937) (54205664973181582505741071155200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 40654248729886186879305803366400000000000000 + (-21915987689059700129782920680268444963200329 : Int) * 1) * (40654248729886186879305803366400000000000000 : Int) = (-21915987689059700129782920680268444963200329 : Int) * 1 * 40654248729886186879305803366400000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) = N3.frac (-21915987689059700129782920680268444963200329) (40654248729886186879305803366400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-1721464171802799170722786938215449 : Int) * 216822659892726330022964284620800 - (-329307446559269586519120806091773 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (-404234385565720824646303713848357 : Int) * 867290639570905320091857138483200 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))) = N3.frac (-404234385565720824646303713848357) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-1721464171800154178170233284867871 : Int) * 86729063957090532009185713848320 - (-131722978623928467633920701771467 : Int) * 867290639570905320091857138483200) * (867290639570905320091857138483200 : Int) = (-404234385560869501831026267153201 : Int) * 867290639570905320091857138483200 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))) = N3.frac (-404234385560869501831026267153201) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (260187191871271596027557141544960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-404234385565720824646303713848357 : Int) * (260187191871271596027557141544960000000000000 : Int) = (-26359262285656421306350293733732179170414417 : Int) * 300000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)))) = N3.frac (-26359262285656421306350293733732179170414417) (260187191871271596027557141544960000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (86729063957090532009185713848320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-404234385560869501831026267153201 : Int) * (86729063957090532009185713848320000000000000 : Int) = (-8786420761780025630206332621952886882758927 : Int) * 300000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)))) = N3.frac (-8786420761780025630206332621952886882758927) (86729063957090532009185713848320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (54205664973181582505741071155200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (260187191871271596027557141544960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (1300935959356357980137785707724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-29221316918961199268984496317459200234978937 : Int) * 260187191871271596027557141544960000000000000 + (-26359262285656421306350293733732179170414417 : Int) * 54205664973181582505741071155200000000000000) * (1300935959356357980137785707724800000000000000 : Int) = (-833107917483350888987379380287681701491566573 : Int) * 54205664973181582505741071155200000000000000 * 260187191871271596027557141544960000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) = N3.frac (-833107917483350888987379380287681701491566573) (1300935959356357980137785707724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (40654248729886186879305803366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (86729063957090532009185713848320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (1300935959356357980137785707724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-21915987689059700129782920680268444963200329 : Int) * 86729063957090532009185713848320000000000000 + (-8786420761780025630206332621952886882758927 : Int) * 40654248729886186879305803366400000000000000) * (1300935959356357980137785707724800000000000000 : Int) = (-833107917476610788606148451097883542063794433 : Int) * 40654248729886186879305803366400000000000000 * 86729063957090532009185713848320000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) = N3.frac (-833107917476610788606148451097883542063794433) (1300935959356357980137785707724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-1007582157360569884165295721759213 : Int) * 867290639570905320091857138483200 - (-1721464171800154178170233284867871 : Int) * 433645319785452660045928569241600) * (173458127914181064018371427696640 : Int) = (-58740028584197118032071631730111 : Int) * 433645319785452660045928569241600 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))) = N3.frac (-58740028584197118032071631730111) (173458127914181064018371427696640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (27102832486590791252870535577600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-62973884834980378136178047192839 : Int) * 867290639570905320091857138483200 - (-1721464171802799170722786938215449 : Int) * 27102832486590791252870535577600) * (867290639570905320091857138483200 : Int) = (-293700142916572929634910571955399 : Int) * 27102832486590791252870535577600 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))) = N3.frac (-293700142916572929634910571955399) (867290639570905320091857138483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (86729063957090532009185713848320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-58740028584197118032071631730111 : Int) * (86729063957090532009185713848320000000000000 : Int) = (-130942014037140199272599896767056467793379 : Int) * 500000000000 * 173458127914181064018371427696640 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)))) = N3.frac (-130942014037140199272599896767056467793379) (86729063957090532009185713848320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (433645319785452660045928569241600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-293700142916572929634910571955399 : Int) * (433645319785452660045928569241600000000000000 : Int) = (-654710070175864387999146233932719313752011 : Int) * 500000000000 * 867290639570905320091857138483200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)))) = N3.frac (-654710070175864387999146233932719313752011) (433645319785452660045928569241600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (1300935959356357980137785707724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (86729063957090532009185713848320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-833107917483350888987379380287681701491566573 : Int) * 86729063957090532009185713848320000000000000 + (-130942014037140199272599896767056467793379 : Int) * 1300935959356357980137785707724800000000000000) * (650467979678178990068892853862400000000000000 : Int) = (-417536023846953995988234189369593774254233629 : Int) * 1300935959356357980137785707724800000000000000 * 86729063957090532009185713848320000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))))) = N3.frac (-417536023846953995988234189369593774254233629) (650467979678178990068892853862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (1300935959356357980137785707724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (433645319785452660045928569241600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-833107917476610788606148451097883542063794433 : Int) * 433645319785452660045928569241600000000000000 + (-654710070175864387999146233932719313752011 : Int) * 1300935959356357980137785707724800000000000000) * (650467979678178990068892853862400000000000000 : Int) = (-417536023843569190885072944899840850002525233 : Int) * 1300935959356357980137785707724800000000000000 * 433645319785452660045928569241600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))))) = N3.frac (-417536023843569190885072944899840850002525233) (650467979678178990068892853862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (27102832486590791252870535577600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-280434775874801374926815095318309 : Int) * 27102832486590791252870535577600 - (-62973884834980378136178047192839 : Int) * 108411329946363165011482142310400) * (108411329946363165011482142310400 : Int) = (-28539236534879862382102906546953 : Int) * 108411329946363165011482142310400 * 27102832486590791252870535577600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo))) = N3.frac (-28539236534879862382102906546953) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-1121739103498102334575898484599447 : Int) * 433645319785452660045928569241600 - (-1007582157360569884165295721759213 : Int) * 433645319785452660045928569241600) * (216822659892726330022964284620800 : Int) = (-57078473068766225205301381420117 : Int) * 433645319785452660045928569241600 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi))) = N3.frac (-57078473068766225205301381420117) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-28539236534879862382102906546953 : Int) * (1 : Int) = (0 : Int) * 1 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-57078473068766225205301381420117 : Int) * (1 : Int) = (0 : Int) * 1 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-417536023846953995988234189369593774254233629 : Int) * 1 + (0 : Int) * 650467979678178990068892853862400000000000000) * (650467979678178990068892853862400000000000000 : Int) = (-417536023846953995988234189369593774254233629 : Int) * 650467979678178990068892853862400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo))))) = N3.frac (-417536023846953995988234189369593774254233629) (650467979678178990068892853862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-417536023843569190885072944899840850002525233 : Int) * 1 + (0 : Int) * 650467979678178990068892853862400000000000000) * (650467979678178990068892853862400000000000000 : Int) = (-417536023843569190885072944899840850002525233 : Int) * 650467979678178990068892853862400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi))))) = N3.frac (-417536023843569190885072944899840850002525233) (650467979678178990068892853862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-72406071102165199601707943016821 : Int) * 108411329946363165011482142310400 - (12828080569660902919913402952581 : Int) * 433645319785452660045928569241600) * (86729063957090532009185713848320 : Int) = (-24743678676161762256272310965429 : Int) * 433645319785452660045928569241600 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) = N3.frac (-24743678676161762256272310965429) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (54205664973181582505741071155200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-9050758887660170701907622042879 : Int) * 86729063957090532009185713848320 - (10262464455201025706777441027307 : Int) * 54205664973181582505741071155200) * (433645319785452660045928569241600 : Int) = (-123718393377286494149148181479567 : Int) * 54205664973181582505741071155200 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) = N3.frac (-123718393377286494149148181479567) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-41358462836666322994175328382713 : Int) * 216822659892726330022964284620800 - (-21513873252309514277856626079159 : Int) * 108411329946363165011482142310400) * (216822659892726330022964284620800 : Int) = (-61203052421023131710494030686267 : Int) * 108411329946363165011482142310400 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo))) = N3.frac (-61203052421023131710494030686267) (216822659892726330022964284620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-165433851345562126845339416857063 : Int) * 433645319785452660045928569241600 - (-43027746505722193687075148832107 : Int) * 433645319785452660045928569241600) * (108411329946363165011482142310400 : Int) = (-30601526209959983289566067006239 : Int) * 433645319785452660045928569241600 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi))) = N3.frac (-30601526209959983289566067006239) (108411329946363165011482142310400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (216822659892726330022964284620800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-24743678676161762256272310965429 : Int) * 216822659892726330022964284620800 + (-61203052421023131710494030686267 : Int) * 86729063957090532009185713848320) * (433645319785452660045928569241600 : Int) = (-246124498222855074702349616199679 : Int) * 86729063957090532009185713848320 * 216822659892726330022964284620800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) = N3.frac (-246124498222855074702349616199679) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-123718393377286494149148181479567 : Int) * 108411329946363165011482142310400 + (-30601526209959983289566067006239 : Int) * 433645319785452660045928569241600) * (433645319785452660045928569241600 : Int) = (-246124498217126427307412449504523 : Int) * 433645319785452660045928569241600 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) = N3.frac (-246124498217126427307412449504523) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (1292363762216128885882880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-4386622898298600000 : Int) * (157148464642155793327314923 : Int) * (1292363762216128885882880000000000000000 : Int) = (-3446755267158742553175514849882215450039 : Int) * 3943981207934963641 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-3446755267158742553175514849882215450039) (1292363762216128885882880000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (10338910097729031087063040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-4386622898298600000 : Int) * (1257187716482548928405104471 : Int) * (10338910097729031087063040000000000000000 : Int) = (-27574042122910386994444415012962705765203 : Int) * 3943981207934963641 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-27574042122910386994444415012962705765203) (10338910097729031087063040000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-89552233509188804362163823761727 : Int) * 433645319785452660045928569241600 - (-165433851345562126845339416857063 : Int) * 108411329946363165011482142310400) * (86729063957090532009185713848320 : Int) = (-38555016538238618120663175637969 : Int) * 108411329946363165011482142310400 * 433645319785452660045928569241600 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo))) = N3.frac (-38555016538238618120663175637969) (86729063957090532009185713848320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (867290639570905320091857138483200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (108411329946363165011482142310400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-716417868071297595227799550072449 : Int) * 108411329946363165011482142310400 - (-41358462836666322994175328382713 : Int) * 867290639570905320091857138483200) * (173458127914181064018371427696640 : Int) = (-77110033075593402254879384602149 : Int) * 867290639570905320091857138483200 * 108411329946363165011482142310400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi))) = N3.frac (-77110033075593402254879384602149) (173458127914181064018371427696640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (1292363762216128885882880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (86729063957090532009185713848320 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2646760985018631958288138240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-3446755267158742553175514849882215450039 : Int) * 86729063957090532009185713848320 + (-38555016538238618120663175637969 : Int) * 1292363762216128885882880000000000000000) * (2646760985018631958288138240000000000000000 : Int) = (-8235560516457468827292833551901092915507997 : Int) * 1292363762216128885882880000000000000000 * 86729063957090532009185713848320 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) = N3.frac (-8235560516457468827292833551901092915507997) (2646760985018631958288138240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (10338910097729031087063040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (173458127914181064018371427696640 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-27574042122910386994444415012962705765203 : Int) * 173458127914181064018371427696640 + (-77110033075593402254879384602149 : Int) * 10338910097729031087063040000000000000000) * (5293521970037263916576276480000000000000000 : Int) = (-16471121025535873825203373268684909502174561 : Int) * 10338910097729031087063040000000000000000 * 173458127914181064018371427696640 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) = N3.frac (-16471121025535873825203373268684909502174561) (5293521970037263916576276480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2646760985018631958288138240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2646760985018631958288138240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-8235560516457468827292833551901092915507997 : Int) * 1 + (0 : Int) * 2646760985018631958288138240000000000000000) * (2646760985018631958288138240000000000000000 : Int) = (-8235560516457468827292833551901092915507997 : Int) * 2646760985018631958288138240000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat)) = N3.frac (-8235560516457468827292833551901092915507997) (2646760985018631958288138240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-16471121025535873825203373268684909502174561 : Int) * 1 + (0 : Int) * 5293521970037263916576276480000000000000000) * (5293521970037263916576276480000000000000000 : Int) = (-16471121025535873825203373268684909502174561 : Int) * 5293521970037263916576276480000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat)) = N3.frac (-16471121025535873825203373268684909502174561) (5293521970037263916576276480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-246124498222855074702349616199679 : Int) * 5293521970037263916576276480000000000000000 - (-16471121025535873825203373268684909502174561 : Int) * 433645319785452660045928569241600) * (5293521970037263916576276480000000000000000 : Int) = (13466671584338912464090707055309921709205811 : Int) * 433645319785452660045928569241600 * 5293521970037263916576276480000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat))) = N3.frac (13466671584338912464090707055309921709205811) (5293521970037263916576276480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2646760985018631958288138240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1323380492509315979144069120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-246124498217126427307412449504523 : Int) * 2646760985018631958288138240000000000000000 - (-8235560516457468827292833551901092915507997 : Int) * 433645319785452660045928569241600) * (1323380492509315979144069120000000000000000 : Int) = (3366667897946976517810807494015356638418061 : Int) * 433645319785452660045928569241600 * 2646760985018631958288138240000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat))) = N3.frac (3366667897946976517810807494015356638418061) (1323380492509315979144069120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (162616994919544747517223213465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-6751207594319297092077903225593767008591359 : Int) * (81308497459772373758611606732800000000000000 : Int) = (-6751207594319297092077903225593767008591359 : Int) * 1 * 162616994919544747517223213465600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo)))))) = N3.frac (-6751207594319297092077903225593767008591359) (81308497459772373758611606732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (10841132994636316501148214231040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (5420566497318158250574107115520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-450080494492007348160997538240067807092081 : Int) * (5420566497318158250574107115520000000000000 : Int) = (-450080494492007348160997538240067807092081 : Int) * 1 * 10841132994636316501148214231040000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi)))))) = N3.frac (-450080494492007348160997538240067807092081) (5420566497318158250574107115520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (5293521970037263916576276480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (5420566497318158250574107115520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (677570812164769781321763389440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((13466671584338912464090707055309921709205811 : Int) * 5420566497318158250574107115520000000000000 - (-450080494492007348160997538240067807092081 : Int) * 5293521970037263916576276480000000000000000) * (677570812164769781321763389440000000000000000 : Int) = (1779994024606881713923735195359678454664853933 : Int) * 5293521970037263916576276480000000000000000 * 5420566497318158250574107115520000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))))))) = N3.frac (1779994024606881713923735195359678454664853933) (677570812164769781321763389440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1323380492509315979144069120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (81308497459772373758611606732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (2032712436494309343965290168320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((3366667897946976517810807494015356638418061 : Int) * 81308497459772373758611606732800000000000000 - (-6751207594319297092077903225593767008591359 : Int) * 1323380492509315979144069120000000000000000) * (2032712436494309343965290168320000000000000000 : Int) = (5339982081104538358659347891447431971824925671 : Int) * 1323380492509315979144069120000000000000000 * 81308497459772373758611606732800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))))))) = N3.frac (5339982081104538358659347891447431971824925671) (2032712436494309343965290168320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (677570812164769781321763389440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((1779994024606881713923735195359678454664853933 : Int) * 650467979678178990068892853862400000000000000 - (-417536023843569190885072944899840850002525233 : Int) * 677570812164769781321763389440000000000000000) * (16261699491954474751722321346560000000000000000 : Int) = (53158257186654390906296468311128304162019625217 : Int) * 677570812164769781321763389440000000000000000 * 650467979678178990068892853862400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)))))) = N3.frac (53158257186654390906296468311128304162019625217) (16261699491954474751722321346560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (2032712436494309343965290168320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (650467979678178990068892853862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((5339982081104538358659347891447431971824925671 : Int) * 650467979678178990068892853862400000000000000 - (-417536023846953995988234189369593774254233629 : Int) * 2032712436494309343965290168320000000000000000) * (5420566497318158250574107115520000000000000000 : Int) = (17719419081670052256326879288606433376985082031 : Int) * 2032712436494309343965290168320000000000000000 * 650467979678178990068892853862400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)))))) = N3.frac (17719419081670052256326879288606433376985082031) (5420566497318158250574107115520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (173654584527 : Int) * (549755813888 : Int) = (173654584527 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G018082FS48.d.lo) = N3.frac (173654584527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (43413646349 : Int) * (137438953472 : Int) = (43413646349 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G018082FS48.d.hi) = N3.frac (43413646349) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((53158257186654390906296468311128304162019625217 : Int) * 137438953472 - (43413646349 : Int) * 16261699491954474751722321346560000000000000000) * (16261699491954474751722321346560000000000000000 : Int) = (48021579025602680583220046409858304162019625217 : Int) * 16261699491954474751722321346560000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G018082FS48.d.hi)) = N3.frac (48021579025602680583220046409858304162019625217) (16261699491954474751722321346560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((17719419081670052256326879288606433376985082031 : Int) * 549755813888 - (173654584527 : Int) * 5420566497318158250574107115520000000000000000) * (5420566497318158250574107115520000000000000000 : Int) = (16007193036554447989540113831588933376985082031 : Int) * 5420566497318158250574107115520000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G018082FS48.d.lo)) = N3.frac (16007193036554447989540113831588933376985082031) (5420566497318158250574107115520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G018082D.lo = N3.frac (48021579025602680583220046409858304162019625217) (16261699491954474751722321346560000000000000000) := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G018082D.hi = N3.frac (16007193036554447989540113831588933376985082031) (5420566497318158250574107115520000000000000000) := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (48021579025602680583220046409858304162019625217 : Int) * 16261699491954474751722321346560000000000000000 = (48021579025602680583220046409858304162019625217 : Int) * 16261699491954474751722321346560000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.lo)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G018082FS48.d.hi)) = q11EdgeS005G018082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (16007193036554447989540113831588933376985082031 : Int) * 5420566497318158250574107115520000000000000000 = (16007193036554447989540113831588933376985082031 : Int) * 5420566497318158250574107115520000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E2.l.hi) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E2.a.hi)))) - (((q11EdgeS005G018082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * q11EdgeS005G018082E0.l.lo) + (q11EdgeS005G018082Yp * q11EdgeS005G018082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 0 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 5 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 6 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 7 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082PE.getD 8 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 0 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 1 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 2 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 4 dflt).l.hi) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G018082Xp * (q11EdgeS005G018082FE.getD 3 dflt).l.lo) + (q11EdgeS005G018082Yp * (q11EdgeS005G018082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G018082FS48.d.lo)) = q11EdgeS005G018082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G018082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G018082C q11LiteralS005G018082S = q11EdgeS005G018082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G018082C q11LiteralS005G018082S q11EdgeS005G018082X q11EdgeS005G018082Y q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 q11EdgeS005G018082W
    q11EdgeS005G018082X_exact q11EdgeS005G018082Y_exact q11EdgeS005G018082PE_exact q11EdgeS005G018082FE_exact q11EdgeS005G018082E0_exact q11EdgeS005G018082E2_exact q11LiteralS005G018082FS48_exact q11EdgeS005G018082WCore_exact
theorem q11EdgeS005G018082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G018082C q11LiteralS005G018082S = (q11EdgeS005G018082W, q11EdgeS005G018082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G018082C q11LiteralS005G018082S q11EdgeS005G018082X q11EdgeS005G018082Y q11EdgeS005G018082Xp q11EdgeS005G018082Yp q11EdgeS005G018082PE q11EdgeS005G018082FE q11EdgeS005G018082E0 q11EdgeS005G018082E2 q11LiteralS005G018082FS48 q11EdgeS005G018082W q11EdgeS005G018082D
    q11EdgeS005G018082X_exact q11EdgeS005G018082Y_exact q11EdgeS005G018082Xp_exact q11EdgeS005G018082Yp_exact q11EdgeS005G018082PE_exact q11EdgeS005G018082FE_exact q11EdgeS005G018082E0_exact q11EdgeS005G018082E2_exact q11LiteralS005G018082FS48_exact q11EdgeS005G018082WCore_exact q11EdgeS005G018082DCore_exact
def q11EdgeS005G018082TAtanMagnitude : Rat := ((1715803371 : Rat) / 1000000000)
def q11EdgeS005G018082TAtanReduced : Rat := ((1000000000 : Rat) / 1715803371)
def q11EdgeS005G018082TAtanRatio : Rat := ((284196629 : Rat) / 4431606742)
def q11EdgeS005G018082TAtanDown : Rat := ((8813888403 : Rat) / 137438953472)
def q11EdgeS005G018082TAtanUp : Rat := ((70511107225 : Rat) / 1099511627776)
def q11EdgeS005G018082TAtanIndex : Nat := 2
theorem q11EdgeS005G018082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G018082T = q11EdgeS005G018082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G018082T = N3.frac (1715803371) (1000000000) := by simp only [q11LiteralS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (1715803371 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G018082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082TAtanMagnitude = N3.frac (1715803371) (1000000000) := by simp only [q11EdgeS005G018082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1715803371 : Int) * 1000000000 = (1715803371 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G018082T = q11EdgeS005G018082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G018082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082TAtanMagnitude = q11EdgeS005G018082TAtanReduced := by
  have hBridge1 : q11EdgeS005G018082TAtanMagnitude = N3.frac (1715803371) (1000000000) := by simp only [q11EdgeS005G018082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G018082TAtanReduced = N3.frac (1000000000) (1715803371) := by simp only [q11EdgeS005G018082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (1715803371 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G018082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (1715803371 : Int) = (1000000000 : Int) * 1 * (1715803371 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G018082TAtanMagnitude) = N3.frac (1000000000) (1715803371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G018082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G018082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G018082TAtanMagnitude) = N3.frac (1000000000) (1715803371) := hBridge14.trans hBridge13
  have hInt16 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 1715803371 = (1000000000 : Int) * 1715803371 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G018082TAtanMagnitude) = q11EdgeS005G018082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G018082TAtanIndex_exact : atIdx q11EdgeS005G018082TAtanReduced = q11EdgeS005G018082TAtanIndex := by
  have hBridge1 : q11EdgeS005G018082TAtanReduced = N3.frac (1000000000) (1715803371) := by simp only [q11EdgeS005G018082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1715803371 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1715803371 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1715803371 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1715803371 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (1715803371 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1000000000 : Int) * 8 < (5 : Int) * 1715803371 := by decide +kernel
  have hBridge37 : q11EdgeS005G018082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G018082TAtanIndex]
theorem q11EdgeS005G018082TAtanRatio_exact : (q11EdgeS005G018082TAtanReduced - (q11EdgeS005G018082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082TAtanReduced * ((q11EdgeS005G018082TAtanIndex : Rat) / 4)) = q11EdgeS005G018082TAtanRatio := by
  have hBridge1 : q11EdgeS005G018082TAtanReduced = N3.frac (1000000000) (1715803371) := by simp only [q11EdgeS005G018082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G018082TAtanRatio = N3.frac (284196629) (4431606742) := by simp only [q11EdgeS005G018082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G018082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G018082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3431606742 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 2 - (1 : Int) * 1715803371) * (3431606742 : Int) = (284196629 : Int) * 1715803371 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G018082TAtanReduced - ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (284196629) (3431606742) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (1715803371 : Int) = (500000000 : Int) * 1715803371 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G018082TAtanReduced * ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (1715803371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1715803371 + (500000000 : Int) * 1) * (1715803371 : Int) = (2215803371 : Int) * 1 * 1715803371 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G018082TAtanReduced * ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2215803371) (1715803371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3431606742 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1715803371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4431606742 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2215803371 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (284196629 : Int) * 1715803371 * (4431606742 : Int) = (284196629 : Int) * 3431606742 * (2215803371 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G018082TAtanReduced - ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082TAtanReduced * ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (284196629) (4431606742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (4431606742 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4431606742 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (284196629 : Int) * 4431606742 = (284196629 : Int) * 4431606742 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082TAtanReduced - ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082TAtanReduced * ((q11EdgeS005G018082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082TAtanDown_exact : rdn q11EdgeS005G018082TAtanRatio = q11EdgeS005G018082TAtanDown := by
  have hBridge1 : q11EdgeS005G018082TAtanRatio = N3.frac (284196629) (4431606742) := by simp only [q11EdgeS005G018082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (4431606742 : Nat) := by decide +kernel
  have hInt3 : (70511107224 : Int) * 4431606742 ≤ (284196629 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (284196629 : Int) * 1099511627776 < ((70511107224 : Int)+1) * 4431606742 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G018082TAtanRatio * (1099511627776 : Rat)⌋ = (70511107224 : Int) := N3.floor_mul (70511107224 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G018082TAtanRatio) = N3.frac (70511107224) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (70511107224 : Int) * 137438953472 = (8813888403 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G018082TAtanRatio) = q11EdgeS005G018082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G018082TAtanUp_exact : rup q11EdgeS005G018082TAtanRatio = q11EdgeS005G018082TAtanUp := by
  have hBridge1 : q11EdgeS005G018082TAtanRatio = N3.frac (284196629) (4431606742) := by simp only [q11EdgeS005G018082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G018082TAtanRatio) = N3.frac (-284196629) (4431606742) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (284196629) (4431606742))
  have hInt3 : 0 < (4431606742 : Nat) := by decide +kernel
  have hInt4 : (-70511107225 : Int) * 4431606742 ≤ (-284196629 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-284196629 : Int) * 1099511627776 < ((-70511107225 : Int)+1) * 4431606742 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G018082TAtanRatio) * (1099511627776 : Rat)⌋ = (-70511107225 : Int) := N3.floor_mul (-70511107225 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G018082TAtanRatio) = N3.frac (70511107225) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082TAtanUp = N3.frac (70511107225) (1099511627776) := by simp only [q11EdgeS005G018082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (70511107225 : Int) * 1099511627776 = (70511107225 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G018082TAtanRatio) = q11EdgeS005G018082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G018082TAtanH0 : Rat := ((924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G018082TAtanH1 : Rat := ((48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G018082TAtanH2 : Rat := ((517459299333608288226307412922054576788175603675701541816525977791733 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G018082TAtanH3 : Rat := ((3912418796090707298094615191453211168731505015 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G018082TAtanH4 : Rat := ((207084963587239548388943 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G018082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082TAtanP1 : Rat := ((77684628780537890409 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G018082TAtanP2 : Rat := ((6034901548769975921895264068132094187281 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G018082TAtanP3 : Rat := ((468819086543288760764314478968462760587690858555603099687929 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G018082TAtanP4 : Rat := ((36420036703346254070529775357576767151205747316685295904548132712529427902172961 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G018082TAtanP5 : Rat := ((2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G018082TAtanP6 : Rat := ((219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G018082TAtanH6_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 6 0 = q11EdgeS005G018082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G018082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G018082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G018082TAtanH5_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 5 1 = q11EdgeS005G018082TAtanH5 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-77684628780537890409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH6)) = q11EdgeS005G018082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 5 0 q11EdgeS005G018082TAtanH6 q11EdgeS005G018082TAtanH5
    q11EdgeS005G018082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c4cb08846456282a : q11EdgeS005G018082TAtanH4 = N3.frac (207084963587239548388943) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanH4_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 4 2 = q11EdgeS005G018082TAtanH4 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-77684628780537890409 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-77684628780537890409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH5) = N3.frac (-77684628780537890409) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-77684628780537890409 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207084963587239548388943 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH5)) = N3.frac (207084963587239548388943) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH4 = N3.frac (207084963587239548388943) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c4cb08846456282a
  have hInt23 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (207084963587239548388943 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207084963587239548388943 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH5)) = q11EdgeS005G018082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 4 1 q11EdgeS005G018082TAtanH5 q11EdgeS005G018082TAtanH4
    q11EdgeS005G018082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_08b94762f21a95e9 : q11EdgeS005G018082TAtanH3 = N3.frac (3912418796090707298094615191453211168731505015) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanH3_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 3 3 = q11EdgeS005G018082TAtanH3 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH4 = N3.frac (207084963587239548388943) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c4cb08846456282a
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-77684628780537890409 : Int) * (207084963587239548388943 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1787479835811767830810174933271493760149743 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH4) = N3.frac (-1787479835811767830810174933271493760149743) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1787479835811767830810174933271493760149743 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3912418796090707298094615191453211168731505015 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH4)) = N3.frac (3912418796090707298094615191453211168731505015) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH3 = N3.frac (3912418796090707298094615191453211168731505015) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_08b94762f21a95e9
  have hInt23 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (3912418796090707298094615191453211168731505015 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3912418796090707298094615191453211168731505015 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH4)) = q11EdgeS005G018082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 3 2 q11EdgeS005G018082TAtanH4 q11EdgeS005G018082TAtanH3
    q11EdgeS005G018082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_26420f909905d18c : q11EdgeS005G018082TAtanH2 = N3.frac (517459299333608288226307412922054576788175603675701541816525977791733) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanH2_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 2 4 = q11EdgeS005G018082TAtanH2 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH3 = N3.frac (3912418796090707298094615191453211168731505015) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_08b94762f21a95e9
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-77684628780537890409 : Int) * (3912418796090707298094615191453211168731505015 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-303934801808305564206525500614662735867885291640895688943703901135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH3) = N3.frac (-303934801808305564206525500614662735867885291640895688943703901135) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-303934801808305564206525500614662735867885291640895688943703901135 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517459299333608288226307412922054576788175603675701541816525977791733 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH3)) = N3.frac (517459299333608288226307412922054576788175603675701541816525977791733) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH2 = N3.frac (517459299333608288226307412922054576788175603675701541816525977791733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26420f909905d18c
  have hInt23 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (517459299333608288226307412922054576788175603675701541816525977791733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517459299333608288226307412922054576788175603675701541816525977791733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH3)) = q11EdgeS005G018082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 2 3 q11EdgeS005G018082TAtanH3 q11EdgeS005G018082TAtanH2
    q11EdgeS005G018082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_2d85ab55fda60e21 : q11EdgeS005G018082TAtanH1 = N3.frac (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanH1_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 1 5 = q11EdgeS005G018082TAtanH1 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH2 = N3.frac (517459299333608288226307412922054576788175603675701541816525977791733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26420f909905d18c
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-77684628780537890409 : Int) * (517459299333608288226307412922054576788175603675701541816525977791733 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-40198633577768597642951343992611823251585802286428191463915412459666924019029260180188797 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH2) = N3.frac (-40198633577768597642951343992611823251585802286428191463915412459666924019029260180188797) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-40198633577768597642951343992611823251585802286428191463915412459666924019029260180188797 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH2)) = N3.frac (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH1 = N3.frac (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2d85ab55fda60e21
  have hInt23 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH2)) = q11EdgeS005G018082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 1 4 q11EdgeS005G018082TAtanH2 q11EdgeS005G018082TAtanH1
    q11EdgeS005G018082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_51cbd529109c7bcd : q11EdgeS005G018082TAtanH0 = N3.frac (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanH0_exact : hsum (-q11EdgeS005G018082TAtanDown ^ 2) 0 6 = q11EdgeS005G018082TAtanH0 := by
  have hBridge1 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (-77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082TAtanH1 = N3.frac (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2d85ab55fda60e21
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-77684628780537890409 : Int) * (48895582279815265657905620345372826530546200815727306456540383325210799253498201711997432969 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1266145052805231821454087858165025975978596083976370178245268192066759934255641111071920698303109682415548498107 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH1) = N3.frac (-1266145052805231821454087858165025975978596083976370178245268192066759934255641111071920698303109682415548498107) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1266145052805231821454087858165025975978596083976370178245268192066759934255641111071920698303109682415548498107 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH1)) = N3.frac (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082TAtanH0 = N3.frac (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_51cbd529109c7bcd
  have hInt23 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G018082TAtanDown ^ 2)) * q11EdgeS005G018082TAtanH1)) = q11EdgeS005G018082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G018082TAtanDown ^ 2) 0 5 q11EdgeS005G018082TAtanH1 q11EdgeS005G018082TAtanH0
    q11EdgeS005G018082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G018082TAtanP0_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G018082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_01db4c0adddd99ac : q11EdgeS005G018082TAtanP1 = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP1_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082TAtanP1 := by
  have hBridge1 : q11EdgeS005G018082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP0 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP1 = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_01db4c0adddd99ac
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77684628780537890409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (77684628780537890409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP0 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 0 q11EdgeS005G018082TAtanP0 q11EdgeS005G018082TAtanP1 q11EdgeS005G018082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_bcb49c4fbaacc701 : q11EdgeS005G018082TAtanP2 = N3.frac (6034901548769975921895264068132094187281) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP2_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082TAtanP2 := by
  have hBridge1 : q11EdgeS005G018082TAtanP1 = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_01db4c0adddd99ac
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (77684628780537890409 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6034901548769975921895264068132094187281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP1 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (6034901548769975921895264068132094187281) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP2 = N3.frac (6034901548769975921895264068132094187281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bcb49c4fbaacc701
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6034901548769975921895264068132094187281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6034901548769975921895264068132094187281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP1 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 1 q11EdgeS005G018082TAtanP1 q11EdgeS005G018082TAtanP2 q11EdgeS005G018082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cb9c34c95d0c7f4 : q11EdgeS005G018082TAtanP3 = N3.frac (468819086543288760764314478968462760587690858555603099687929) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP3_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082TAtanP3 := by
  have hBridge1 : q11EdgeS005G018082TAtanP2 = N3.frac (6034901548769975921895264068132094187281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bcb49c4fbaacc701
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6034901548769975921895264068132094187281 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (468819086543288760764314478968462760587690858555603099687929 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP2 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (468819086543288760764314478968462760587690858555603099687929) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP3 = N3.frac (468819086543288760764314478968462760587690858555603099687929) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3cb9c34c95d0c7f4
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468819086543288760764314478968462760587690858555603099687929 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (468819086543288760764314478968462760587690858555603099687929 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP2 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 2 q11EdgeS005G018082TAtanP2 q11EdgeS005G018082TAtanP3 q11EdgeS005G018082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6191fe74722c36f : q11EdgeS005G018082TAtanP4 = N3.frac (36420036703346254070529775357576767151205747316685295904548132712529427902172961) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP4_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082TAtanP4 := by
  have hBridge1 : q11EdgeS005G018082TAtanP3 = N3.frac (468819086543288760764314478968462760587690858555603099687929) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3cb9c34c95d0c7f4
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (468819086543288760764314478968462760587690858555603099687929 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (36420036703346254070529775357576767151205747316685295904548132712529427902172961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP3 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (36420036703346254070529775357576767151205747316685295904548132712529427902172961) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP4 = N3.frac (36420036703346254070529775357576767151205747316685295904548132712529427902172961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e6191fe74722c36f
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36420036703346254070529775357576767151205747316685295904548132712529427902172961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (36420036703346254070529775357576767151205747316685295904548132712529427902172961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP3 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 3 q11EdgeS005G018082TAtanP3 q11EdgeS005G018082TAtanP4 q11EdgeS005G018082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f4ed9780a3024f2 : q11EdgeS005G018082TAtanP5 = N3.frac (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP5_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082TAtanP5 := by
  have hBridge1 : q11EdgeS005G018082TAtanP4 = N3.frac (36420036703346254070529775357576767151205747316685295904548132712529427902172961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e6191fe74722c36f
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (36420036703346254070529775357576767151205747316685295904548132712529427902172961 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP4 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP5 = N3.frac (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2f4ed9780a3024f2
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP4 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 4 q11EdgeS005G018082TAtanP4 q11EdgeS005G018082TAtanP5 q11EdgeS005G018082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_264b6b1894b23f1a : q11EdgeS005G018082TAtanP6 = N3.frac (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanP6_exact : (q11EdgeS005G018082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082TAtanP6 := by
  have hBridge1 : q11EdgeS005G018082TAtanP5 = N3.frac (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2f4ed9780a3024f2
  have hBridge2 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8813888403 : Int) * (8813888403 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (77684628780537890409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G018082TAtanDown ^ 2) = (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanDown) := pow_two q11EdgeS005G018082TAtanDown
  have hBridge9 : (q11EdgeS005G018082TAtanDown ^ 2) = N3.frac (77684628780537890409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2829277031473018719710827464860758092207681698231038136696598509753406481471009364037253405981031049 : Int) * (77684628780537890409 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G018082TAtanP5 * (q11EdgeS005G018082TAtanDown ^ 2)) = N3.frac (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G018082TAtanP6 = N3.frac (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_264b6b1894b23f1a
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082TAtanP5 * (q11EdgeS005G018082TAtanDown ^ 2)) = q11EdgeS005G018082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082TAtanDown ^ 2) 5 q11EdgeS005G018082TAtanP5 q11EdgeS005G018082TAtanP6 q11EdgeS005G018082TAtanP5_exact hBridge19
def q11EdgeS005G018082TAtanSeries : QI := ⟨((2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653 : Rat) / (5005 * 2 ^ 481)), ((2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G018082TAtanShifted : QI := ⟨((1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989 : Rat) / (477313995361328125 * 2 ^ 481)), ((314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS005G018082TAtanPositive : QI := ⟨((621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Rat) / (95462799072265625 * 2 ^ 481)), ((3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G018082TAtanValue : QI := ⟨((286727051235 : Rat) / 274877906944), ((573454102471 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8bf4449de4e5a238 : q11EdgeS005G018082TAtanSeries.lo = N3.frac (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_82c204d2ec7630a4 : q11EdgeS005G018082TAtanSeries.hi = N3.frac (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G018082TAtanSeries_exact : atser q11EdgeS005G018082TAtanRatio = q11EdgeS005G018082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G018082TAtanRatio q11EdgeS005G018082TAtanDown q11EdgeS005G018082TAtanUp q11EdgeS005G018082TAtanH0 q11EdgeS005G018082TAtanP6 q11EdgeS005G018082TAtanSeries
    q11EdgeS005G018082TAtanDown_exact q11EdgeS005G018082TAtanUp_exact q11EdgeS005G018082TAtanH0_exact q11EdgeS005G018082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G018082TAtanSeries.lo = N3.frac (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8bf4449de4e5a238
      have hBridge3 : q11EdgeS005G018082TAtanSeries.hi = N3.frac (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_82c204d2ec7630a4
      have hBridge4 : q11EdgeS005G018082TAtanDown = N3.frac (8813888403) (137438953472) := by simp only [q11EdgeS005G018082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G018082TAtanUp = N3.frac (70511107225) (1099511627776) := by simp only [q11EdgeS005G018082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G018082TAtanH0 = N3.frac (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_51cbd529109c7bcd
      have hBridge7 : q11EdgeS005G018082TAtanP6 = N3.frac (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_264b6b1894b23f1a
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 137438953472 ≤ (8813888403 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (8813888403 : Int) * (924623282779950779941694742620063203696610491997639655649397124424791326126927591640056772424908103800894496440133 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (8149526429237997780238908308145044906188581945826120464301134748909216315045118005977016136737507724431424223200213032477599 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) = N3.frac (8149526429237997780238908308145044906188581945826120464301134748909216315045118005977016136737507724431424223200213032477599) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (8813888403 : Int) * (219791335907283676806359828465946400129337149689745829944901458398736923134841361078599605082891856888998770057188309041 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) = N3.frac (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((8149526429237997780238908308145044906188581945826120464301134748909216315045118005977016136737507724431424223200213032477599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) - ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((8149526429237997780238908308145044906188581945826120464301134748909216315045118005977016136737507724431424223200213032477599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1937216306633085082234774968761074256519562403727525818568977093158414316666080677655404630720480391137081917688315683843649951523 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2001222623956081578734136103069872049877260712651634588424407691698448898319668210336327491125032152836349014447580436499285601848576315881007123363 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) + ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2001222623956081578734136103069872049877260712651634588424407691698448898319668210336327491125032152836349014447580436499285601848576315881007123363) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((70511107225 : Int) * 137438953472 - (8813888403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have hBridge46 : (q11EdgeS005G018082TAtanUp - q11EdgeS005G018082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((2001222623956081578734136103069872049877260712651634588424407691698448898319668210336327491125032152836349014447580436499285601848576315881007123363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) + ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G018082TAtanUp - q11EdgeS005G018082TAtanDown)) = N3.frac (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) - ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G018082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanH0) + ((q11EdgeS005G018082TAtanDown * q11EdgeS005G018082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G018082TAtanUp - q11EdgeS005G018082TAtanDown)) = q11EdgeS005G018082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_83dff7639fba8c49 : q11EdgeS005G018082TAtanShifted.lo = N3.frac (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_0d93ebba8b5e20ce : q11EdgeS005G018082TAtanShifted.hi = N3.frac (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G018082TAtanShifted_exact : atanS q11EdgeS005G018082TAtanReduced = q11EdgeS005G018082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G018082TAtanReduced q11EdgeS005G018082TAtanRatio q11EdgeS005G018082TAtanIndex q11EdgeS005G018082TAtanSeries q11EdgeS005G018082TAtanShifted
    q11EdgeS005G018082TAtanIndex_exact q11EdgeS005G018082TAtanRatio_exact q11EdgeS005G018082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G018082TAtanShifted.lo = N3.frac (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83dff7639fba8c49
      have hBridge3 : q11EdgeS005G018082TAtanShifted.hi = N3.frac (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d93ebba8b5e20ce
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
      have hBridge22 : q11EdgeS005G018082TAtanSeries.lo = N3.frac (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8bf4449de4e5a238
      have hBridge23 : q11EdgeS005G018082TAtanSeries.hi = N3.frac (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_82c204d2ec7630a4
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((231823804500403058107 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2001222623956080087077579995594358729100534766624457068361356821503568600207306478357303658242910358174783359677679260946208981845499756270544450653 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989 : Int) * 500000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G018082TAtanSeries.lo) = N3.frac (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt32 : ((92729521800161223243 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2001222623984502108539601044376117094084131514951946893191907901789924354936067426250449027111341420092773910116577439785530619196680539952501001123 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G018082TAtanSeries.hi) = N3.frac (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G018082TAtanSeries.lo) = q11EdgeS005G018082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt39 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt40 : (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G018082TAtanSeries.hi) = q11EdgeS005G018082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G018082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_5ebcb1ccfcc0ce96 : q11EdgeS005G018082TAtanPositive.lo = N3.frac (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8be523aed2361c2e : q11EdgeS005G018082TAtanPositive.hi = N3.frac (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082TAtanPositive_exact : atanP q11EdgeS005G018082TAtanMagnitude = q11EdgeS005G018082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082TAtanMagnitude q11EdgeS005G018082TAtanReduced q11EdgeS005G018082TAtanShifted q11EdgeS005G018082TAtanPositive q11EdgeS005G018082TAtanReduced_exact q11EdgeS005G018082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G018082TAtanMagnitude = N3.frac (1715803371) (1000000000) := by simp only [q11EdgeS005G018082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082TAtanShifted.lo = N3.frac (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83dff7639fba8c49
  have hBridge3 : q11EdgeS005G018082TAtanShifted.hi = N3.frac (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d93ebba8b5e20ce
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (1715803371 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (314514332753266990281456586099753136605687756297170401477845091697476116840361405895707268781389360955293739354686848519292990990544232509092755904011376358627543 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082TAtanShifted.hi) = N3.frac (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1572571663763624416215435152963286953091865129542862713379912395085735675683124443852029982901734315097571333632320605294959722625097216929968099215858647641686989 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082TAtanShifted.lo) = N3.frac (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082TAtanPositive.lo = N3.frac (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ebcb1ccfcc0ce96
  have hBridge46 : q11EdgeS005G018082TAtanPositive.hi = N3.frac (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8be523aed2361c2e
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082TAtanShifted.hi) = q11EdgeS005G018082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082TAtanShifted.lo) = q11EdgeS005G018082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082TAtanValue_exact : atanI q11LiteralS005G018082T = q11EdgeS005G018082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G018082T q11EdgeS005G018082TAtanMagnitude q11EdgeS005G018082TAtanPositive q11EdgeS005G018082TAtanValue q11EdgeS005G018082TAtanMagnitude_exact q11EdgeS005G018082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G018082T = N3.frac (1715803371) (1000000000) := by simp only [q11LiteralS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082TAtanPositive.lo = N3.frac (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ebcb1ccfcc0ce96
  have hBridge3 : q11EdgeS005G018082TAtanPositive.hi = N3.frac (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8be523aed2361c2e
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (1715803371 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G018082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt10 : (1146908204940 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 264869744849944558503559215789885673055290672234720506266267680435445495832146680412261091237123234959565273666441311381972404318376301283437800502596420635721728 rfl
  have hInt11 : (621714378788799156366172521586205340776970054432049985083048936830029897269682971965447793544765051609267356060556343850031866511902779244037525122271950568122153 : Int) * 1099511627776 < ((1146908204940 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 331151964375959567399184853695389494801754833443005499671311687504502988695171393955343433216336593060718760691111794834142292881438986037957399497403579364278271 rfl
  have hBridge12 : (rdn q11EdgeS005G018082TAtanPositive.lo) = N3.frac (1146908204940) 1099511627776 := root129_rdn_cert (1146908204940 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1146908204942 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1324505155436204478766409734926264242562383397150117586412665875160656983109802442088155128719123150907596241854718971414588465083291099187872673191273239880400895 rfl
  have hInt15 : (3108571893946706317037610928197153036968992525840371098620983885193737545015536929652244040842220699584424256555231852252171665746076669491086173345553369175096371 : Int) * 1099511627776 ≤ (1146908204942 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1655603390693316150747310612500111596722844131238512443275230964539085439526787929749867493548175989193823929933046559665985020915785337419103326808726760119599104 rfl
  have hBridge16 : (rup q11EdgeS005G018082TAtanPositive.hi) = N3.frac (1146908204942) 1099511627776 := root129_rup_cert (1146908204942 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G018082TAtanValue.lo = N3.frac (286727051235) (274877906944) := by simp only [q11EdgeS005G018082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G018082TAtanValue.hi = N3.frac (573454102471) (549755813888) := by simp only [q11EdgeS005G018082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1146908204940 : Int) * 274877906944 = (286727051235 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G018082TAtanPositive.lo) = q11EdgeS005G018082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1146908204942 : Int) * 549755813888 = (573454102471 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G018082TAtanPositive.hi) = q11EdgeS005G018082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G018082T : QI := ⟨((286727051235 : Rat) / 137438953472), ((573454102471 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082T_exact : smul 2 (atanI q11LiteralS005G018082T) = q11EdgeS005G018082T := by
  exact q11TFromAtan082_exact q11LiteralS005G018082T q11EdgeS005G018082TAtanValue q11EdgeS005G018082T q11EdgeS005G018082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G018082TAtanValue.lo = N3.frac (286727051235) (274877906944) := by simp only [q11EdgeS005G018082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G018082TAtanValue.hi = N3.frac (573454102471) (549755813888) := by simp only [q11EdgeS005G018082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G018082T.lo = N3.frac (286727051235) (137438953472) := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G018082T.hi = N3.frac (573454102471) (274877906944) := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (286727051235 : Int) * (137438953472 : Int) = (286727051235 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G018082TAtanValue.lo) = N3.frac (286727051235) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (286727051235 : Int) * 137438953472 = (286727051235 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G018082TAtanValue.lo) = q11EdgeS005G018082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (573454102471 : Int) * (274877906944 : Int) = (573454102471 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G018082TAtanValue.hi) = N3.frac (573454102471) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (573454102471 : Int) * 274877906944 = (573454102471 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G018082TAtanValue.hi) = q11EdgeS005G018082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
