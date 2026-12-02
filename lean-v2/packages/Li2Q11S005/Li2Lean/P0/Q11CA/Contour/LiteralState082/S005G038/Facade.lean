/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.Edges08_08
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

def q11EdgeS005G038082PE : List EV := [q11EdgeS005G038082P00, q11EdgeS005G038082P01, q11EdgeS005G038082P02, q11EdgeS005G038082P03, q11EdgeS005G038082P04, q11EdgeS005G038082P05, q11EdgeS005G038082P06, q11EdgeS005G038082P07, q11EdgeS005G038082P08]
def q11EdgeS005G038082FE : List EV := [q11EdgeS005G038082F00, q11EdgeS005G038082F01, q11EdgeS005G038082F02, q11EdgeS005G038082F03, q11EdgeS005G038082F04]
theorem q11EdgeS005G038082PE_exact : q11PEdges q11EdgeS005G038082X q11EdgeS005G038082Y = q11EdgeS005G038082PE := by
  change [edge (q11EdgeS005G038082X - pinnedEdge 0) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 1) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 2) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 3) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 4) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 5) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 6) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 7) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X - pinnedEdge 8) q11EdgeS005G038082Y] = q11EdgeS005G038082PE
  rw [q11EdgeS005G038082P00_exact, q11EdgeS005G038082P01_exact, q11EdgeS005G038082P02_exact, q11EdgeS005G038082P03_exact, q11EdgeS005G038082P04_exact, q11EdgeS005G038082P05_exact, q11EdgeS005G038082P06_exact, q11EdgeS005G038082P07_exact, q11EdgeS005G038082P08_exact]
  rfl
theorem q11EdgeS005G038082FE_exact : q11FEdges q11EdgeS005G038082X q11EdgeS005G038082Y = q11EdgeS005G038082FE := by
  change [edge (q11EdgeS005G038082X + frequencyEdge 0) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X + frequencyEdge 1) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X + frequencyEdge 2) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X + frequencyEdge 3) q11EdgeS005G038082Y, edge (q11EdgeS005G038082X + frequencyEdge 4) q11EdgeS005G038082Y] = q11EdgeS005G038082FE
  rw [q11EdgeS005G038082F00_exact, q11EdgeS005G038082F01_exact, q11EdgeS005G038082F02_exact, q11EdgeS005G038082F03_exact, q11EdgeS005G038082F04_exact]
  rfl
def q11EdgeS005G038082W : QI := ⟨((-244786870791410966838605467891386415099011798938441183 : Rat) / 371513882839723439928775802880000000000000000000000000), ((-61196717632797416574577982701923643906163487005684183 : Rat) / 92878470709930859982193950720000000000000000000000000)⟩
def q11EdgeS005G038082D : QI := ⟨((184196873724455638007776015966108371630607438509 : Rat) / 63405036004646133747844403691520000000000000000), ((2878076153444320417318784208315604375530564249 : Rat) / 990703687572595839810068807680000000000000000)⟩
theorem q11EdgeS005G038082WCore_exact : q11WIcore q11EdgeS005G038082X q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 = q11EdgeS005G038082W := by
  exact q11WICore082_exact q11EdgeS005G038082X q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G038082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G038082X = (Li2Lean.P0.Q11Data.N3.frac (-135388489290472022387639) (922664708991158604445000)) := by unfold q11EdgeS005G038082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G038082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (703772920815) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (351886460411) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G038082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (404419089883) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (101104772471) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G038082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (440769003363) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (881538006727) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G038082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (115995725203) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (463982900813) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G038082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (476151453529) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (952302907061) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G038082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (478795048735) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (14962345273) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G038082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (236533978981) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (118266989493) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G038082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (229937936683) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (919751746735) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G038082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (219974082519) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (439948165039) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G038082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-658043744987) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-329021872493) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G038082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-223801399005) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-895205596017) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G038082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-229281124467) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-229281123243) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G038082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (918330727999) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (918330729043) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G038082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1199325181073) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2398650362151) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G038082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (350774693037) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (175387346519) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G038082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (413505987339) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (206752993671) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G038082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-87943286187) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-175886572333) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G038082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((703772920815 : Int) * (549755813888) - (439948165039) * (1099511627776)) * (1099511627776) = (-176123409263) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (703772920815) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (439948165039) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-176123409263) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((351886460411 : Int) * (274877906944) - (219974082519) * (549755813888)) * (549755813888) = (-88061704627) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (351886460411) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (219974082519) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-88061704627) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-176123409263) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-88061704627) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((350774693037 : Int) * (549755813888) - (206752993671) * (1099511627776)) * (1099511627776) = (-62731294305) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (350774693037) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (206752993671) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-62731294305) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((175387346519 : Int) * (1099511627776) - (413505987339) * (549755813888)) * (1099511627776) = (-62731294301) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (175387346519) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (413505987339) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-62731294301) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-62731294305) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-62731294301) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-176123409263 : Int) * (1099511627776) + (-62731294305) * (1099511627776)) * (68719476736) = (-14928418973) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-176123409263) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (-62731294305) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-14928418973) (68719476736)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-88061704627 : Int) * (1099511627776) + (-62731294301) * (549755813888)) * (1099511627776) = (-238854703555) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-88061704627) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (-62731294301) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-238854703555) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14928418973) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-238854703555) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (60467754368444570300907520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-135388489290472022387639 : Int) * (157148464642155793327314923)) * (60467754368444570300907520000000000000000000000000) = (-21276093222218630900900823264341250084191335436797) * (922664708991158604445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-135388489290472022387639) (922664708991158604445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-21276093222218630900900823264341250084191335436797) (60467754368444570300907520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-135388489290472022387639 : Int) * (1257187716482548928405104471)) * (483742034947556562407260160000000000000000000000000) = (-170208745689110552812919978393177033870636654033969) * (922664708991158604445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-135388489290472022387639) (922664708991158604445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-170208745689110552812919978393177033870636654033969) (483742034947556562407260160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (922664708991158604445000) := by decide +kernel
      have hN3W0077 : (-135388489290472022387639 : Int) * 1 < (0 : Int) * (922664708991158604445000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-135388489290472022387639) (922664708991158604445000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21276093222218630900900823264341250084191335436797) (60467754368444570300907520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-170208745689110552812919978393177033870636654033969) (483742034947556562407260160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-658043744987 : Int) * (549755813888) - (175387346519) * (1099511627776)) * (1099511627776) = (-1008818438025) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-658043744987) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (175387346519) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1008818438025) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-329021872493 : Int) * (1099511627776) - (350774693037) * (549755813888)) * (1099511627776) = (-1008818438023) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-329021872493) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (350774693037) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1008818438023) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1008818438025) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1008818438023) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (60467754368444570300907520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (30233877184222285150453760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-21276093222218630900900823264341250084191335436797 : Int) * (1099511627776) + (-1008818438025) * (60467754368444570300907520000000000000000000000000)) * (30233877184222285150453760000000000000000000000000) = (-38378083174543075761793000355506040166988856194961) * (60467754368444570300907520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-21276093222218630900900823264341250084191335436797) (60467754368444570300907520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1008818438025) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-38378083174543075761793000355506040166988856194961) (30233877184222285150453760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-170208745689110552812919978393177033870636654033969 : Int) * (1099511627776) + (-1008818438023) * (483742034947556562407260160000000000000000000000000)) * (483742034947556562407260160000000000000000000000000) = (-614049330703170796158782083196374417751251888408969) * (483742034947556562407260160000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-170208745689110552812919978393177033870636654033969) (483742034947556562407260160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1008818438023) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-614049330703170796158782083196374417751251888408969) (483742034947556562407260160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38378083174543075761793000355506040166988856194961) (30233877184222285150453760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-614049330703170796158782083196374417751251888408969) (483742034947556562407260160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (30233877184222285150453760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (30233877184222285150453760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-38378083174543075761793000355506040166988856194961 : Int) * (2000000000000000000000) + (1693147180559945309417) * (30233877184222285150453760000000000000000000000000)) * (30233877184222285150453760000000000000000000000000) = (-12782881218612265606572208538768822646413327234961) * (30233877184222285150453760000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-38378083174543075761793000355506040166988856194961) (30233877184222285150453760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12782881218612265606572208538768822646413327234961) (30233877184222285150453760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-614049330703170796158782083196374417751251888408969 : Int) * (1000000000000000000000) + (846573590279972654709) * (483742034947556562407260160000000000000000000000000)) * (483742034947556562407260160000000000000000000000000) = (-204526099408277833675007543111105159140839794968969) * (483742034947556562407260160000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-614049330703170796158782083196374417751251888408969) (483742034947556562407260160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-204526099408277833675007543111105159140839794968969) (483742034947556562407260160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12782881218612265606572208538768822646413327234961) (30233877184222285150453760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-204526099408277833675007543111105159140839794968969) (483742034947556562407260160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((703772920815 : Int) * (137438953472) - (101104772471) * (1099511627776)) * (1099511627776) = (-105065258953) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (703772920815) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (101104772471) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-105065258953) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((351886460411 : Int) * (549755813888) - (404419089883) * (549755813888)) * (17179869184) = (-1641644671) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (351886460411) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (404419089883) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1641644671) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-105065258953) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1641644671) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-105065258953)) * (103079215104000000000000) = (-735456812671) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-105065258953) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-1641644671)) * (1610612736000000000000) = (-11491512697) * (93750000000) * (17179869184) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1641644671) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((404419089883 : Int) * (1099511627776) - (881538006727) * (549755813888)) * (1099511627776) = (-72699826961) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (404419089883) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (881538006727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-72699826961) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((101104772471 : Int) * (549755813888) - (440769003363) * (137438953472)) * (549755813888) = (-36349913479) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (101104772471) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (440769003363) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-36349913479) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-72699826961) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-36349913479) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-72699826961)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-72699826961) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-36349913479)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-36349913479) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((440769003363 : Int) * (549755813888) - (463982900813) * (549755813888)) * (274877906944) = (-11606948725) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (440769003363) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (463982900813) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-11606948725) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((881538006727 : Int) * (137438953472) - (115995725203) * (1099511627776)) * (1099511627776) = (-46427794897) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (881538006727) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (115995725203) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-46427794897) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11606948725) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-46427794897) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (164926744166400000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-11606948725)) * (164926744166400000000) = (-2000158735216915097) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-11606948725) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-2000158735216915097) (164926744166400000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-46427794897)) * (16492674416640000000000) = (-200015873508767190941) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-46427794897) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-200015873508767190941) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2000158735216915097) (164926744166400000000)), (Li2Lean.P0.Q11Data.N3.frac (-200015873508767190941) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((115995725203 : Int) * (1099511627776) - (952302907061) * (137438953472)) * (1099511627776) = (-24337105437) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (115995725203) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (952302907061) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-24337105437) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((463982900813 : Int) * (549755813888) - (476151453529) * (549755813888)) * (137438953472) = (-3042138179) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (463982900813) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (476151453529) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3042138179) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-24337105437) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3042138179) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-24337105437)) * (137438953472000000000000) = (-1678766512024600111391) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-24337105437) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1678766512024600111391) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-3042138179)) * (51539607552000000000000) = (-629537441879888082691) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3042138179) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-629537441879888082691) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1678766512024600111391) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-629537441879888082691) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((476151453529 : Int) * (17179869184) - (14962345273) * (549755813888)) * (549755813888) = (-2643595207) * (549755813888) * (17179869184) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (476151453529) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (14962345273) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (-2643595207) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((952302907061 : Int) * (549755813888) - (478795048735) * (1099511627776)) * (1099511627776) = (-5287190409) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (952302907061) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (478795048735) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5287190409) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2643595207) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-5287190409) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-2643595207)) * (4123168604160000000000) = (-13791857826010369259) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2643595207) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-13791857826010369259) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-5287190409)) * (2748779069440000000000) = (-9194571875311773111) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5287190409) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-9194571875311773111) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13791857826010369259) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9194571875311773111) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((478795048735 : Int) * (137438953472) - (118266989493) * (549755813888)) * (549755813888) = (5727090763) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (478795048735) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (118266989493) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (5727090763) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((14962345273 : Int) * (274877906944) - (236533978981) * (17179869184)) * (274877906944) = (2863545387) * (17179869184) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (14962345273) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (236533978981) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (2863545387) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5727090763) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2863545387) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (5727090763)) * (51539607552000000000000) = (460542294347592058153) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5727090763) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (460542294347592058153) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2863545387)) * (8589934592000000000000) = (76757049205358962499) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2863545387) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (76757049205358962499) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (460542294347592058153) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (76757049205358962499) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((236533978981 : Int) * (1099511627776) - (919751746735) * (274877906944)) * (1099511627776) = (26384169189) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (236533978981) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (919751746735) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26384169189) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((118266989493 : Int) * (274877906944) - (229937936683) * (137438953472)) * (274877906944) = (6596042303) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (118266989493) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (229937936683) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (6596042303) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26384169189) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6596042303) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (26384169189)) * (34359738368000000000000) = (824505287147455276937) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26384169189) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (824505287147455276937) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (6596042303)) * (25769803776000000000000) = (618378965899653957697) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6596042303) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (618378965899653957697) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (824505287147455276937) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (618378965899653957697) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((229937936683 : Int) * (549755813888) - (439948165039) * (274877906944)) * (549755813888) = (19927708327) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (229937936683) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (439948165039) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19927708327) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((919751746735 : Int) * (274877906944) - (219974082519) * (1099511627776)) * (1099511627776) = (39855416659) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (919751746735) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (219974082519) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (39855416659) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19927708327) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (39855416659) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (19927708327)) * (51539607552000000000000) = (1868222655636322291673) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19927708327) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1868222655636322291673) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (39855416659)) * (103079215104000000000000) = (3736445311741394583341) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (39855416659) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3736445311741394583341) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1868222655636322291673) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3736445311741394583341) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-223801399005 : Int) * (549755813888) - (-329021872493) * (274877906944)) * (549755813888) = (-118580925517) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-223801399005) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-329021872493) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-118580925517) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-895205596017 : Int) * (1099511627776) - (-658043744987) * (1099511627776)) * (549755813888) = (-118580925515) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-895205596017) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-658043744987) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-118580925515) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-118580925517) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-118580925515) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-118580925517)) * (103079215104000000000000) = (-17302040956387037463947) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-118580925517) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-118580925515)) * (20615843020800000000000) = (-3460408191219043836473) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-118580925515) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((-229281124467 : Int) * (1099511627776) - (-895205596017) * (1099511627776)) * (549755813888) = (332962235775) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (-229281124467) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-895205596017) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (332962235775) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((-229281123243 : Int) * (274877906944) - (-223801399005) * (1099511627776)) * (1099511627776) = (665924472777) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (-229281123243) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-223801399005) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (665924472777) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (332962235775) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (665924472777) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (2199023255552000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (332962235775)) * (2199023255552000000000) = (289490098398532012137) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (332962235775) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (289490098398532012137) (2199023255552000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (665924472777)) * (109951162777600000000000) = (14474504946596618447479) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (665924472777) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14474504946596618447479) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (289490098398532012137) (2199023255552000000000)), (Li2Lean.P0.Q11Data.N3.frac (14474504946596618447479) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((918330727999 : Int) * (1099511627776) - (-229281123243) * (1099511627776)) * (549755813888) = (573805925621) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (918330727999) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-229281123243) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (573805925621) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((918330729043 : Int) * (1099511627776) - (-229281124467) * (1099511627776)) * (549755813888) = (573805926755) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (918330729043) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-229281124467) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (573805926755) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (573805925621) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (573805926755) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (573805925621)) * (274877906944000000000000) = (1279115883635659728769) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (573805925621) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1279115883635659728769) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (573805926755)) * (54975581388800000000000) = (255823177232709649739) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (573805926755) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (255823177232709649739) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1279115883635659728769) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (255823177232709649739) (54975581388800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1199325181073 : Int) * (1099511627776) - (918330729043) * (549755813888)) * (1099511627776) = (1480319633103) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1199325181073) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (918330729043) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1480319633103) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2398650362151 : Int) * (1099511627776) - (918330727999) * (1099511627776)) * (137438953472) = (185039954269) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2398650362151) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (918330727999) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (185039954269) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1480319633103) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (185039954269) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1480319633103)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1480319633103) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (185039954269)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (185039954269) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-14928418973 : Int) * (483742034947556562407260160000000000000000000000000) - (-204526099408277833675007543111105159140839794968969) * (68719476736)) * (483742034947556562407260160000000000000000000000000) = (99439388688817263912976444669141963340058544968969) * (68719476736) * (483742034947556562407260160000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-14928418973) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-204526099408277833675007543111105159140839794968969) (483742034947556562407260160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (99439388688817263912976444669141963340058544968969) (483742034947556562407260160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (30233877184222285150453760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (60467754368444570300907520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-238854703555 : Int) * (30233877184222285150453760000000000000000000000000) - (-12782881218612265606572208538768822646413327234961) * (1099511627776)) * (60467754368444570300907520000000000000000000000000) = (12429923598006896321831223023054768038340570485547) * (1099511627776) * (30233877184222285150453760000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-238854703555) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12782881218612265606572208538768822646413327234961) (30233877184222285150453760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12429923598006896321831223023054768038340570485547) (60467754368444570300907520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (99439388688817263912976444669141963340058544968969) (483742034947556562407260160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12429923598006896321831223023054768038340570485547) (60467754368444570300907520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-735456812671) * (1)) * (103079215104000000000000) = (-735456812671) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (1610612736000000000000) + (-11491512697) * (1)) * (1610612736000000000000) = (-11491512697) * (1) * (1610612736000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-735456812671 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-735456812671) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-11491512697 : Int) * (1) + (0) * (1610612736000000000000)) * (1610612736000000000000) = (-11491512697) * (1610612736000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (164926744166400000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-735456812671 : Int) * (164926744166400000000) + (-2000158735216915097) * (103079215104000000000000)) * (4294967296000000000000) = (-52087467093584531179) * (103079215104000000000000) * (164926744166400000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-735456812671) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2000158735216915097) (164926744166400000000)) = (Li2Lean.P0.Q11Data.N3.frac (-52087467093584531179) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-11491512697 : Int) * (16492674416640000000000) + (-200015873508767190941) * (1610612736000000000000)) * (137438953472000000000000) = (-1666798946887002341319) * (1610612736000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-11491512697) (1610612736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-200015873508767190941) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1666798946887002341319) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-52087467093584531179) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1666798946887002341319) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-52087467093584531179 : Int) * (137438953472000000000000) + (-1678766512024600111391) * (4294967296000000000000)) * (137438953472000000000000) = (-3345565459019305109119) * (4294967296000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-52087467093584531179) (4294967296000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1678766512024600111391) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3345565459019305109119) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-1666798946887002341319 : Int) * (51539607552000000000000) + (-629537441879888082691) * (137438953472000000000000)) * (82463372083200000000000) = (-2007339275140022337097) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-1666798946887002341319) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-629537441879888082691) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2007339275140022337097) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3345565459019305109119) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2007339275140022337097) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-3345565459019305109119 : Int) * (4123168604160000000000) + (-13791857826010369259) * (137438953472000000000000)) * (412316860416000000000000) = (-11415882159658952253257) * (137438953472000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-3345565459019305109119) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-13791857826010369259) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11415882159658952253257) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-2007339275140022337097 : Int) * (2748779069440000000000) + (-9194571875311773111) * (82463372083200000000000)) * (82463372083200000000000) = (-2283176431399375530427) * (82463372083200000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-2007339275140022337097) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-9194571875311773111) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2283176431399375530427) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11415882159658952253257) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2283176431399375530427) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-11415882159658952253257 : Int) * (51539607552000000000000) + (460542294347592058153) * (412316860416000000000000)) * (137438953472000000000000) = (-2577181268292738596011) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-11415882159658952253257) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (460542294347592058153) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2577181268292738596011) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2283176431399375530427 : Int) * (8589934592000000000000) + (76757049205358962499) * (82463372083200000000000)) * (412316860416000000000000) = (-7731543795139647452183) * (82463372083200000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2283176431399375530427) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (76757049205358962499) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7731543795139647452183) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2577181268292738596011) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7731543795139647452183) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-2577181268292738596011 : Int) * (34359738368000000000000) + (824505287147455276937) * (137438953472000000000000)) * (137438953472000000000000) = (720839880297082511737) * (137438953472000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-2577181268292738596011) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (824505287147455276937) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (720839880297082511737) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-7731543795139647452183 : Int) * (25769803776000000000000) + (618378965899653957697) * (412316860416000000000000)) * (412316860416000000000000) = (2162519659254815870969) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-7731543795139647452183) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (618378965899653957697) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2162519659254815870969) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (720839880297082511737) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2162519659254815870969) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((720839880297082511737 : Int) * (51539607552000000000000) + (1868222655636322291673) * (137438953472000000000000)) * (82463372083200000000000) = (3421660177196365173719) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (720839880297082511737) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1868222655636322291673) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((2162519659254815870969 : Int) * (103079215104000000000000) + (3736445311741394583341) * (412316860416000000000000)) * (412316860416000000000000) = (17108300906220394204333) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (2162519659254815870969) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3736445311741394583341) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (3421660177196365173719)) * (41231686041600000000000) = (3421660177196365173719) * (1) * (82463372083200000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17108300906220394204333)) * (206158430208000000000000) = (17108300906220394204333) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (483742034947556562407260160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (46439235354965429991096975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((99439388688817263912976444669141963340058544968969 : Int) * (206158430208000000000000) - (17108300906220394204333) * (483742034947556562407260160000000000000000000000000)) * (46439235354965429991096975360000000000000000000000000) = (5692366500412830613765774206077359327310614213505399) * (483742034947556562407260160000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (99439388688817263912976444669141963340058544968969) (483742034947556562407260160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17108300906220394204333) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5692366500412830613765774206077359327310614213505399) (46439235354965429991096975360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (60467754368444570300907520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (46439235354965429991096975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((12429923598006896321831223023054768038340570485547 : Int) * (41231686041600000000000) - (3421660177196365173719) * (60467754368444570300907520000000000000000000000000)) * (46439235354965429991096975360000000000000000000000000) = (5692366514114608316345833471938088183302790798915721) * (60467754368444570300907520000000000000000000000000) * (41231686041600000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (12429923598006896321831223023054768038340570485547) (60467754368444570300907520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3421660177196365173719) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5692366514114608316345833471938088183302790798915721) (46439235354965429991096975360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5692366500412830613765774206077359327310614213505399) (46439235354965429991096975360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5692366514114608316345833471938088183302790798915721) (46439235354965429991096975360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (-17302040956387037463947) * (1)) * (103079215104000000000000) = (-17302040956387037463947) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (20615843020800000000000) + (-3460408191219043836473) * (1)) * (20615843020800000000000) = (-3460408191219043836473) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (2199023255552000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-17302040956387037463947 : Int) * (2199023255552000000000) + (289490098398532012137) * (103079215104000000000000)) * (824633720832000000000000) = (-29857540751646795160201) * (103079215104000000000000) * (2199023255552000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-17302040956387037463947) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (289490098398532012137) (2199023255552000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-29857540751646795160201) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-3460408191219043836473 : Int) * (109951162777600000000000) + (14474504946596618447479) * (20615843020800000000000)) * (329853488332800000000000) = (-11943016219714846041131) * (20615843020800000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-3460408191219043836473) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14474504946596618447479) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11943016219714846041131) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-29857540751646795160201) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11943016219714846041131) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((-29857540751646795160201 : Int) * (274877906944000000000000) + (1279115883635659728769) * (824633720832000000000000)) * (412316860416000000000000) = (-13010096550369907986947) * (824633720832000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (-29857540751646795160201) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1279115883635659728769) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((-11943016219714846041131 : Int) * (54975581388800000000000) + (255823177232709649739) * (329853488332800000000000)) * (329853488332800000000000) = (-10408077156318588142697) * (329853488332800000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (-11943016219714846041131) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (255823177232709649739) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((-13010096550369907986947 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (-13010096550369907986947) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((-10408077156318588142697 : Int) * (1) + (0) * (329853488332800000000000)) * (329853488332800000000000) = (-10408077156318588142697) * (329853488332800000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (46439235354965429991096975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (371513882839723439928775802880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((5692366500412830613765774206077359327310614213505399 : Int) * (329853488332800000000000) - (-10408077156318588142697) * (46439235354965429991096975360000000000000000000000000)) * (371513882839723439928775802880000000000000000000000000) = (57261546115353689481496317885440509186951911999058817) * (46439235354965429991096975360000000000000000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (5692366500412830613765774206077359327310614213505399) (46439235354965429991096975360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-10408077156318588142697) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (57261546115353689481496317885440509186951911999058817) (371513882839723439928775802880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (46439235354965429991096975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (30959490236643619994064650240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((5692366514114608316345833471938088183302790798915721 : Int) * (412316860416000000000000) - (-13010096550369907986947) * (46439235354965429991096975360000000000000000000000000)) * (30959490236643619994064650240000000000000000000000000) = (4771795526629296786525694662879090673323232196021939) * (46439235354965429991096975360000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (5692366514114608316345833471938088183302790798915721) (46439235354965429991096975360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-13010096550369907986947) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4771795526629296786525694662879090673323232196021939) (30959490236643619994064650240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57261546115353689481496317885440509186951911999058817) (371513882839723439928775802880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4771795526629296786525694662879090673323232196021939) (30959490236643619994064650240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-175886572333) * (51539607552000000000000)) * (51539607552000000000000) = (20951379726644208314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-175886572333) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-87943286187) * (103079215104000000000000)) * (103079215104000000000000) = (41902759461060469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-87943286187) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G038082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20951379726644208314171)) * (25769803776000000000000) = (20951379726644208314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41902759461060469454039)) * (51539607552000000000000) = (41902759461060469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G038082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (371513882839723439928775802880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (371513882839723439928775802880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((57261546115353689481496317885440509186951911999058817 : Int) * (51539607552000000000000) - (41902759461060469454039) * (371513882839723439928775802880000000000000000000000000)) * (371513882839723439928775802880000000000000000000000000) = (-244786870791410966838605467891386415099011798938441183) * (371513882839723439928775802880000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (57261546115353689481496317885440509186951911999058817) (371513882839723439928775802880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41902759461060469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-244786870791410966838605467891386415099011798938441183) (371513882839723439928775802880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (30959490236643619994064650240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (92878470709930859982193950720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((4771795526629296786525694662879090673323232196021939 : Int) * (25769803776000000000000) - (20951379726644208314171) * (30959490236643619994064650240000000000000000000000000)) * (92878470709930859982193950720000000000000000000000000) = (-61196717632797416574577982701923643906163487005684183) * (30959490236643619994064650240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (4771795526629296786525694662879090673323232196021939) (30959490236643619994064650240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20951379726644208314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-61196717632797416574577982701923643906163487005684183) (92878470709930859982193950720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G038082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-244786870791410966838605467891386415099011798938441183) (371513882839723439928775802880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-61196717632797416574577982701923643906163487005684183) (92878470709930859982193950720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G038082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-244786870791410966838605467891386415099011798938441183) (371513882839723439928775802880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-61196717632797416574577982701923643906163487005684183) (92878470709930859982193950720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G038082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G038082FS48.v))) q11EdgeS005G038082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082E0.g q11EdgeS005G038082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G038082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F00.g q11EdgeS005G038082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P00.g q11EdgeS005G038082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P01.g q11EdgeS005G038082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P02.g q11EdgeS005G038082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P03.g q11EdgeS005G038082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P04.g q11EdgeS005G038082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P05.g q11EdgeS005G038082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P06.g q11EdgeS005G038082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082P07.g q11EdgeS005G038082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F01.g q11EdgeS005G038082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F02.g q11EdgeS005G038082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F03.g q11EdgeS005G038082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G038082F04.g q11EdgeS005G038082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G038082FS48.v))) = q11EdgeS005G038082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G038082DCore_exact : q11DIcore q11EdgeS005G038082Xp q11EdgeS005G038082Yp q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 = q11EdgeS005G038082D := by
  refine q11DICore082_exact q11EdgeS005G038082Xp q11EdgeS005G038082Yp q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 q11EdgeGlobals082L11 q11EdgeS005G038082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G038082Xp = N3.frac (-17353031581173900000) (184532941798231720889) := by simp only [q11EdgeS005G038082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G038082Yp = N3.frac (-42143543671795064083581) (36906588359646344177800) := by simp only [q11EdgeS005G038082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G038082FS48.c0 = N3.frac (-5459624807099233756158506994342377590071803863477649743854963284722031700681259449866308992698392830129422984931929979798610860839249254319920546072207988842216307181547043127552679952216915431604753918997840849677230248366734348933354735605026041519052168608867529425332347060097718335058890642858892187182937313648327276332195071731071198764885697970416565033045727810273463013743206989756278626127897352440493898745845133761672122329119110213640865488054032268860795254991179452884575991996301763531503061220754110180992834114145069102344518347981202870088726007490264908838224472207167156945716426065945978316859435732167593148811638539750917587641374604043572620643576211276628012716379341383754472012678475041205757714140274490439865715369347640439819067447182862787808860726861940751233247640956797784862123266353288184927236471133961100157914347000167764561881184715764711700991395511374391919165978000909494060968485547151525487938070808287622349660448831703937919) (5909455307631474324511969543156192353020907162446828367450059103704511646775220983651435800029700926423332350587422830688584306562858880761488835731692241394399095369368172961623147134500078304211457072567065284418211941881358432465267659138815962090038211860070262485107502681213064326099490409708826841051768310329781650692208189433895881998141347481362954278936355407555480218774873565449815344442658435964307206496972006311732794541213708466869585194742564439624596200877738351348018033880356941241103249314480586281616209444235457452106376350727626391305511916211193718154144397422868251906269144173941308333788152188971617707455809943744332737185246797290749593670528795837268259107217667327366085131625041721757281364808603122004602482925915027083674074254987680984754200256477406592009958772757671689261467177224146624154319006723738628368922211449760631546751963101783060756215573526485923131518528446836426638609373573315680655172052345921729458339551168296062081) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G038082FS48.c1 = N3.frac (974051428946373728073008367714740884827774741720591265817947011422940969232857956594297126450108523056454045616065920753799512444779572842674883616888397237393212687714021203924372347567668808314624782403057451128072007010844283727320518758213132095766982436129775819103364723821597657257665116269805310600224083237995823258328886250042286607635153878101523670603370006192587202585379547540626990905716983054429160572909859407711646575064192507223907638503162486055944783921538646973235727697783050364465477017120914028014074983262987105528235613329642500935735084837695491415055877682194105485633675715704770367045683258204528889752775393282770449399953825457001547968621698293914356035556687373458929611537957389549394495853646656205185999254743782256344509810331862696498008903401626033903994192532494412149334690797537600755598883884225818311819145442779205301979469310554200865286254013581163752882047803804554337870568485438676732505867548758600146619805197404298472154153686241391489991) (1090489172342410380995488774176446880776980807642858916843625760740100640262997940796840320195517532896732777485234366488893513396526282509715435438134744315260137320629781131160587274187266506074479506972015211858052798442247700158252915308853327018592991193913233019851111458870931807107207930996316077406850862301821976981125265120178353308183595979465692341054336864465859486916582763711075946839333042808695305764202701542116861348712349711078129363662761986658897080863913205961109698799782056620708600221119438635178341296772896909026679755759628480268027985055048838160066495402243822102046762873434778869788156295350394327246744966256862409391730654359292167598148454757443372042816492546969978824422880516475507949057363653202632985900173248388160421971711459980239255919386417581875270226713585945736155420884196599123037830046092218647194295809817415097057487235382791910501466664627787749668012692392694791460473039280183629989760659425240435216825980135124056086346313758608510009) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G038082FS48.s0 = N3.frac (2261450640319274676519233191831727836438991394825415005133193186536876683243267683100821848042042335044769436272109810789578797906282653732522245037605625333436853948764466819866218625590576814228349018705492414526466243572728076159357956180000160038024079564772672450964413152965468719683631032491826887103029673640317150477811624763141319415239645603401216119287785013130323953049314412417197498800215555738827513384782408128980793062488772028791587732395578012839084099009896130026666907815408387902899432723200962102280220766409299118310040315684476105031714814567615632100124733167174842310502280043464969159983036900895825014856772211912608431742782298401228202334342964599489456350324063832982216211325410031492421617688295271883364420865681626765458060595672924106388109744960051892643532039694313692780926825225152154315614731851637159071016094657491665194065935761203608772869823312850669247038937198695142101335965837409884071976801196227872127490923664000000000) (5909455307631474324511969543156192353020907162446828367450059103704511646775220983651435800029700926423332350587422830688584306562858880761488835731692241394399095369368172961623147134500078304211457072567065284418211941881358432465267659138815962090038211860070262485107502681213064326099490409708826841051768310329781650692208189433895881998141347481362954278936355407555480218774873565449815344442658435964307206496972006311732794541213708466869585194742564439624596200877738351348018033880356941241103249314480586281616209444235457452106376350727626391305511916211193718154144397422868251906269144173941308333788152188971617707455809943744332737185246797290749593670528795837268259107217667327366085131625041721757281364808603122004602482925915027083674074254987680984754200256477406592009958772757671689261467177224146624154319006723738628368922211449760631546751963101783060756215573526485923131518528446836426638609373573315680655172052345921729458339551168296062081) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G038082FS48.s1 = N3.frac (-490296286711986696473009567513911486077294553498342305102261827066298142438483842561600136735107026618567284803549187400423458062036899486930189230664331019355566942828504338903671658976947568781203279429335939086217992394175589557217285274482991892491957716714564226231182774718161264433518824231026495725375753684394865939634648140745014806790302168460084667630913155672145563907476585858458796409667279773692911521610866427331683890797093247706664185851304308018976752454266165139815740475846043488479707547161436201372217207016221955174541536603585473530438523692950319792197676674796686808931983620128912123058756394574360921608268391970558058063180562895680816720850286864814465469144797849668482033789843196002487562707271239950127610006093257333552213650234480421808574916681294888171040044428970825035373407828603988742572879843315310707522777711261042598160371291608491187575419161864908895958655685082156204513301922894231578159435918588066929748808332871594539085412659323000000000) (1090489172342410380995488774176446880776980807642858916843625760740100640262997940796840320195517532896732777485234366488893513396526282509715435438134744315260137320629781131160587274187266506074479506972015211858052798442247700158252915308853327018592991193913233019851111458870931807107207930996316077406850862301821976981125265120178353308183595979465692341054336864465859486916582763711075946839333042808695305764202701542116861348712349711078129363662761986658897080863913205961109698799782056620708600221119438635178341296772896909026679755759628480268027985055048838160066495402243822102046762873434778869788156295350394327246744966256862409391730654359292167598148454757443372042816492546969978824422880516475507949057363653202632985900173248388160421971711459980239255919386417581875270226713585945736155420884196599123037830046092218647194295809817415097057487235382791910501466664627787749668012692392694791460473039280183629989760659425240435216825980135124056086346313758608510009) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G038082FS48.v.lo = N3.frac (-87943286187) (274877906944) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G038082FS48.v.hi = N3.frac (-175886572333) (549755813888) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G038082FS48.d.lo = N3.frac (2811284379) (274877906944) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G038082FS48.d.hi = N3.frac (2811284561) (274877906944) := by simp only [q11LiteralS005G038082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G038082P00.g.lo = N3.frac (703772920815) (1099511627776) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G038082P00.g.hi = N3.frac (351886460411) (549755813888) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G038082P00.l.lo = N3.frac (-124030199423) (137438953472) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G038082P00.l.hi = N3.frac (-1984483190741) (2199023255552) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G038082P00.a.lo = N3.frac (-748543093281) (549755813888) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G038082P00.a.hi = N3.frac (-23391971665) (17179869184) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G038082PE.getD 0 dflt).g.lo = q11EdgeS005G038082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G038082PE.getD 0 dflt).g.lo = N3.frac (703772920815) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G038082PE.getD 0 dflt).g.hi = q11EdgeS005G038082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G038082PE.getD 0 dflt).g.hi = N3.frac (351886460411) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G038082PE.getD 0 dflt).l.lo = q11EdgeS005G038082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G038082PE.getD 0 dflt).l.lo = N3.frac (-124030199423) (137438953472) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G038082PE.getD 0 dflt).l.hi = q11EdgeS005G038082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G038082PE.getD 0 dflt).l.hi = N3.frac (-1984483190741) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G038082PE.getD 0 dflt).a.lo = q11EdgeS005G038082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G038082PE.getD 0 dflt).a.lo = N3.frac (-748543093281) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G038082PE.getD 0 dflt).a.hi = q11EdgeS005G038082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G038082PE.getD 0 dflt).a.hi = N3.frac (-23391971665) (17179869184) := hBridge33.trans hBridge22
  have hInt35 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-17353031581173900000 : Int) * 1 < (0 : Int) * 184532941798231720889 := by decide +kernel
  have hBridge38 : q11EdgeS005G038082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-17353031581173900000 : Int) * (-1984483190741 : Int) * (12681007200929226749568880738304 : Int) = (1076149983788666294324714371875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) = N3.frac (1076149983788666294324714371875) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (60966380773698205526773465088 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-17353031581173900000 : Int) * (-124030199423 : Int) * (60966380773698205526773465088 : Int) = (5173797999054364974621778125 : Int) * 184532941798231720889 * 137438953472 := by decide +kernel
  have hBridge48 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) = N3.frac (5173797999054364974621778125) (60966380773698205526773465088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (36906588359646344177800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-42143543671795064083581 : Int) * 1 < (0 : Int) * 36906588359646344177800 := by decide +kernel
  have hBridge52 : q11EdgeS005G038082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (126810072009292267495688807383040 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-42143543671795064083581 : Int) * (-23391971665 : Int) * (126810072009292267495688807383040 : Int) = (197164115886664039745997188746473 : Int) * 36906588359646344177800 * 17179869184 := by decide +kernel
  have hBridge57 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi) = N3.frac (197164115886664039745997188746473) (126810072009292267495688807383040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-42143543671795064083581 : Int) * (-748543093281 : Int) * (20289611521486762799310209181286400 : Int) = (31546258541908389903031345263519261 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo) = N3.frac (31546258541908389903031345263519261) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (126810072009292267495688807383040 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (126810072009292267495688807383040 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((1076149983788666294324714371875 : Int) * 126810072009292267495688807383040 + (197164115886664039745997188746473 : Int) * 12681007200929226749568880738304) * (126810072009292267495688807383040 : Int) = (207925615724550702689244332465223 : Int) * 12681007200929226749568880738304 * 126810072009292267495688807383040 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) = N3.frac (207925615724550702689244332465223) (126810072009292267495688807383040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (60966380773698205526773465088 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((5173797999054364974621778125 : Int) * 20289611521486762799310209181286400 + (31546258541908389903031345263519261 : Int) * 60966380773698205526773465088) * (20289611521486762799310209181286400 : Int) = (33268098515993682566585473023519261 : Int) * 60966380773698205526773465088 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) = N3.frac (33268098515993682566585473023519261) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G038082P01.g.lo = N3.frac (404419089883) (549755813888) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G038082P01.g.hi = N3.frac (101104772471) (137438953472) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G038082P01.l.lo = N3.frac (-1402377845635) (2199023255552) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G038082P01.l.hi = N3.frac (-1402377845633) (2199023255552) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G038082P01.a.lo = N3.frac (-775558681715) (549755813888) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G038082P01.a.hi = N3.frac (-387779340857) (274877906944) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G038082PE.getD 1 dflt).g.lo = q11EdgeS005G038082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G038082PE.getD 1 dflt).g.lo = N3.frac (404419089883) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G038082PE.getD 1 dflt).g.hi = q11EdgeS005G038082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G038082PE.getD 1 dflt).g.hi = N3.frac (101104772471) (137438953472) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G038082PE.getD 1 dflt).l.lo = q11EdgeS005G038082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G038082PE.getD 1 dflt).l.lo = N3.frac (-1402377845635) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G038082PE.getD 1 dflt).l.hi = q11EdgeS005G038082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G038082PE.getD 1 dflt).l.hi = N3.frac (-1402377845633) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G038082PE.getD 1 dflt).a.lo = q11EdgeS005G038082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G038082PE.getD 1 dflt).a.lo = N3.frac (-775558681715) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G038082PE.getD 1 dflt).a.hi = q11EdgeS005G038082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G038082PE.getD 1 dflt).a.hi = N3.frac (-387779340857) (274877906944) := hBridge89.trans hBridge78
  have hInt91 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-17353031581173900000 : Int) * (-1402377845633 : Int) * (12681007200929226749568880738304 : Int) = (760484595125252045097768084375 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) = N3.frac (760484595125252045097768084375) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (975462092379171288428375441408 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-17353031581173900000 : Int) * (-1402377845635 : Int) * (975462092379171288428375441408 : Int) = (58498815009718200736276265625 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) = N3.frac (58498815009718200736276265625) (975462092379171288428375441408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-42143543671795064083581 : Int) * (-387779340857 : Int) * (10144805760743381399655104590643200 : Int) = (16342395586426883492317114936168917 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge105 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi) = N3.frac (16342395586426883492317114936168917) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-42143543671795064083581 : Int) * (-775558681715 : Int) * (4057922304297352559862041836257280 : Int) = (6536958234579182105661204987284283 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo) = N3.frac (6536958234579182105661204987284283) (4057922304297352559862041836257280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((760484595125252045097768084375 : Int) * 10144805760743381399655104590643200 + (16342395586426883492317114936168917 : Int) * 12681007200929226749568880738304) * (10144805760743381399655104590643200 : Int) = (16950783262527085128395329403668917 : Int) * 12681007200929226749568880738304 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) = N3.frac (16950783262527085128395329403668917) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (975462092379171288428375441408 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((58498815009718200736276265625 : Int) * 4057922304297352559862041836257280 + (6536958234579182105661204987284283 : Int) * 975462092379171288428375441408) * (4057922304297352559862041836257280 : Int) = (6780313305019609820724114252284283 : Int) * 975462092379171288428375441408 * 4057922304297352559862041836257280 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) = N3.frac (6780313305019609820724114252284283) (4057922304297352559862041836257280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G038082P02.g.lo = N3.frac (440769003363) (549755813888) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G038082P02.g.hi = N3.frac (881538006727) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G038082P02.l.lo = N3.frac (-469938202399) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G038082P02.l.hi = N3.frac (-234969101199) (549755813888) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G038082P02.a.lo = N3.frac (-396177291999) (274877906944) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G038082P02.a.hi = N3.frac (-1584709167993) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G038082PE.getD 2 dflt).g.lo = q11EdgeS005G038082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G038082PE.getD 2 dflt).g.lo = N3.frac (440769003363) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G038082PE.getD 2 dflt).g.hi = q11EdgeS005G038082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G038082PE.getD 2 dflt).g.hi = N3.frac (881538006727) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G038082PE.getD 2 dflt).l.lo = q11EdgeS005G038082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G038082PE.getD 2 dflt).l.lo = N3.frac (-469938202399) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G038082PE.getD 2 dflt).l.hi = q11EdgeS005G038082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G038082PE.getD 2 dflt).l.hi = N3.frac (-234969101199) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G038082PE.getD 2 dflt).a.lo = q11EdgeS005G038082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G038082PE.getD 2 dflt).a.lo = N3.frac (-396177291999) (274877906944) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G038082PE.getD 2 dflt).a.hi = q11EdgeS005G038082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G038082PE.getD 2 dflt).a.hi = N3.frac (-1584709167993) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-17353031581173900000 : Int) * (-234969101199 : Int) * (3170251800232306687392220184576 : Int) = (127419569803321659134922065625 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) = N3.frac (127419569803321659134922065625) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-17353031581173900000 : Int) * (-469938202399 : Int) * (6340503600464613374784440369152 : Int) = (254839139607185600506755815625 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) = N3.frac (254839139607185600506755815625) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-42143543671795064083581 : Int) * (-1584709167993 : Int) * (40579223042973525598620418362572800 : Int) = (66785260028407016264695763522022933 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi) = N3.frac (66785260028407016264695763522022933) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-42143543671795064083581 : Int) * (-396177291999 : Int) * (10144805760743381399655104590643200 : Int) = (16696315007133361723927787178568419 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge158 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo) = N3.frac (16696315007133361723927787178568419) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((127419569803321659134922065625 : Int) * 40579223042973525598620418362572800 + (66785260028407016264695763522022933 : Int) * 3170251800232306687392220184576) * (40579223042973525598620418362572800 : Int) = (68416230521889533501622765962022933 : Int) * 3170251800232306687392220184576 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) = N3.frac (68416230521889533501622765962022933) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (780369673903337030742700353126400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((254839139607185600506755815625 : Int) * 10144805760743381399655104590643200 + (16696315007133361723927787178568419 : Int) * 6340503600464613374784440369152) * (780369673903337030742700353126400 : Int) = (1315696740808066052672199729505263 : Int) * 6340503600464613374784440369152 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) = N3.frac (1315696740808066052672199729505263) (780369673903337030742700353126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G038082P03.g.lo = N3.frac (115995725203) (137438953472) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G038082P03.g.hi = N3.frac (463982900813) (549755813888) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G038082P03.l.lo = N3.frac (-556773110419) (2199023255552) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G038082P03.l.hi = N3.frac (-556773110417) (2199023255552) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G038082P03.a.lo = N3.frac (-803787710161) (549755813888) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G038082P03.a.hi = N3.frac (-50236731885) (34359738368) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G038082PE.getD 3 dflt).g.lo = q11EdgeS005G038082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G038082PE.getD 3 dflt).g.lo = N3.frac (115995725203) (137438953472) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G038082PE.getD 3 dflt).g.hi = q11EdgeS005G038082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G038082PE.getD 3 dflt).g.hi = N3.frac (463982900813) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G038082PE.getD 3 dflt).l.lo = q11EdgeS005G038082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G038082PE.getD 3 dflt).l.lo = N3.frac (-556773110419) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G038082PE.getD 3 dflt).l.hi = q11EdgeS005G038082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G038082PE.getD 3 dflt).l.hi = N3.frac (-556773110417) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G038082PE.getD 3 dflt).a.lo = q11EdgeS005G038082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G038082PE.getD 3 dflt).a.lo = N3.frac (-803787710161) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G038082PE.getD 3 dflt).a.hi = q11EdgeS005G038082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G038082PE.getD 3 dflt).a.hi = N3.frac (-50236731885) (34359738368) := hBridge185.trans hBridge174
  have hInt187 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-17353031581173900000 : Int) * (-556773110417 : Int) * (12681007200929226749568880738304 : Int) = (301928167769206997599328634375 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) = N3.frac (301928167769206997599328634375) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-17353031581173900000 : Int) * (-556773110419 : Int) * (12681007200929226749568880738304 : Int) = (301928167770291562073152003125 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) = N3.frac (301928167770291562073152003125) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (253620144018584534991377614766080 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-42143543671795064083581 : Int) * (-50236731885 : Int) * (253620144018584534991377614766080 : Int) = (423430780824751414206650385536037 : Int) * 36906588359646344177800 * 34359738368 := by decide +kernel
  have hBridge201 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi) = N3.frac (423430780824751414206650385536037) (253620144018584534991377614766080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-42143543671795064083581 : Int) * (-803787710161 : Int) * (20289611521486762799310209181286400 : Int) = (33874462466022256680203825906966541 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo) = N3.frac (33874462466022256680203825906966541) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (253620144018584534991377614766080 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (253620144018584534991377614766080 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((301928167769206997599328634375 : Int) * 253620144018584534991377614766080 + (423430780824751414206650385536037 : Int) * 12681007200929226749568880738304) * (253620144018584534991377614766080 : Int) = (429469344180135554158636958223537 : Int) * 12681007200929226749568880738304 * 253620144018584534991377614766080 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) = N3.frac (429469344180135554158636958223537) (253620144018584534991377614766080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((301928167770291562073152003125 : Int) * 20289611521486762799310209181286400 + (33874462466022256680203825906966541 : Int) * 12681007200929226749568880738304) * (20289611521486762799310209181286400 : Int) = (34357547534454723179520869111966541 : Int) * 12681007200929226749568880738304 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) = N3.frac (34357547534454723179520869111966541) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G038082P04.g.lo = N3.frac (476151453529) (549755813888) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G038082P04.g.hi = N3.frac (952302907061) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G038082P04.l.lo = N3.frac (-14376274235) (137438953472) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G038082P04.l.hi = N3.frac (-230020387757) (2199023255552) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G038082P04.a.lo = N3.frac (-1624132647469) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G038082P04.a.hi = N3.frac (-1624132647467) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G038082PE.getD 4 dflt).g.lo = q11EdgeS005G038082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G038082PE.getD 4 dflt).g.lo = N3.frac (476151453529) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G038082PE.getD 4 dflt).g.hi = q11EdgeS005G038082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G038082PE.getD 4 dflt).g.hi = N3.frac (952302907061) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G038082PE.getD 4 dflt).l.lo = q11EdgeS005G038082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G038082PE.getD 4 dflt).l.lo = N3.frac (-14376274235) (137438953472) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G038082PE.getD 4 dflt).l.hi = q11EdgeS005G038082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G038082PE.getD 4 dflt).l.hi = N3.frac (-230020387757) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G038082PE.getD 4 dflt).a.lo = q11EdgeS005G038082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G038082PE.getD 4 dflt).a.lo = N3.frac (-1624132647469) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G038082PE.getD 4 dflt).a.hi = q11EdgeS005G038082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G038082PE.getD 4 dflt).a.hi = N3.frac (-1624132647467) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-17353031581173900000 : Int) * (-230020387757 : Int) * (12681007200929226749568880738304 : Int) = (124735970408158978101498196875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) = N3.frac (124735970408158978101498196875) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-17353031581173900000 : Int) * (-14376274235 : Int) * (792562950058076671848055046144 : Int) = (7795998150611614050764578125 : Int) * 184532941798231720889 * 137438953472 := by decide +kernel
  have hBridge244 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) = N3.frac (7795998150611614050764578125) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-42143543671795064083581 : Int) * (-1624132647467 : Int) * (40579223042973525598620418362572800 : Int) = (68446705157313651566329333695939327 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi) = N3.frac (68446705157313651566329333695939327) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-42143543671795064083581 : Int) * (-1624132647469 : Int) * (40579223042973525598620418362572800 : Int) = (68446705157397938653672923824106489 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo) = N3.frac (68446705157397938653672923824106489) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((124735970408158978101498196875 : Int) * 40579223042973525598620418362572800 + (68446705157313651566329333695939327 : Int) * 12681007200929226749568880738304) * (40579223042973525598620418362572800 : Int) = (68845860262619760296254127925939327 : Int) * 12681007200929226749568880738304 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) = N3.frac (68845860262619760296254127925939327) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (3121478695613348122970801412505600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((7795998150611614050764578125 : Int) * 40579223042973525598620418362572800 + (68446705157397938653672923824106489 : Int) * 792562950058076671848055046144) * (3121478695613348122970801412505600 : Int) = (5295835404823788714851697709546653 : Int) * 792562950058076671848055046144 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) = N3.frac (5295835404823788714851697709546653) (3121478695613348122970801412505600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G038082P05.g.lo = N3.frac (478795048735) (549755813888) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G038082P05.g.hi = N3.frac (14962345273) (17179869184) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G038082P05.l.lo = N3.frac (27367023859) (1099511627776) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G038082P05.l.hi = N3.frac (6841755965) (274877906944) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G038082P05.a.lo = N3.frac (-818335080975) (549755813888) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G038082P05.a.hi = N3.frac (-409167540487) (274877906944) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G038082PE.getD 5 dflt).g.lo = q11EdgeS005G038082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G038082PE.getD 5 dflt).g.lo = N3.frac (478795048735) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G038082PE.getD 5 dflt).g.hi = q11EdgeS005G038082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G038082PE.getD 5 dflt).g.hi = N3.frac (14962345273) (17179869184) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G038082PE.getD 5 dflt).l.lo = q11EdgeS005G038082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G038082PE.getD 5 dflt).l.lo = N3.frac (27367023859) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G038082PE.getD 5 dflt).l.hi = q11EdgeS005G038082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G038082PE.getD 5 dflt).l.hi = N3.frac (6841755965) (274877906944) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G038082PE.getD 5 dflt).a.lo = q11EdgeS005G038082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G038082PE.getD 5 dflt).a.lo = N3.frac (-818335080975) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G038082PE.getD 5 dflt).a.hi = q11EdgeS005G038082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G038082PE.getD 5 dflt).a.hi = N3.frac (-409167540487) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-17353031581173900000 : Int) * (6841755965 : Int) * (1585125900116153343696110092288 : Int) = (-3710162729104059750853546875 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge287 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) = N3.frac (-3710162729104059750853546875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-17353031581173900000 : Int) * (27367023859 : Int) * (6340503600464613374784440369152 : Int) = (-14840650915873956766502503125 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) = N3.frac (-14840650915873956766502503125) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-42143543671795064083581 : Int) * (-409167540487 : Int) * (10144805760743381399655104590643200 : Int) = (17243770111594859523385388369443947 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge297 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi) = N3.frac (17243770111594859523385388369443947) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (811584460859470511972408367251456 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-42143543671795064083581 : Int) * (-818335080975 : Int) * (811584460859470511972408367251456 : Int) = (1379501608929274503617702872118859 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo) = N3.frac (1379501608929274503617702872118859) (811584460859470511972408367251456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-3710162729104059750853546875 : Int) * 10144805760743381399655104590643200 + (17243770111594859523385388369443947 : Int) * 1585125900116153343696110092288) * (10144805760743381399655104590643200 : Int) = (17220025070128593540979925669443947 : Int) * 1585125900116153343696110092288 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) = N3.frac (17220025070128593540979925669443947) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (811584460859470511972408367251456 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (811584460859470511972408367251456 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-14840650915873956766502503125 : Int) * 811584460859470511972408367251456 + (1379501608929274503617702872118859 : Int) * 6340503600464613374784440369152) * (811584460859470511972408367251456 : Int) = (1377602005612042637151590551718859 : Int) * 6340503600464613374784440369152 * 811584460859470511972408367251456 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) = N3.frac (1377602005612042637151590551718859) (811584460859470511972408367251456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G038082P06.g.lo = N3.frac (236533978981) (274877906944) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G038082P06.g.hi = N3.frac (118266989493) (137438953472) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G038082P06.l.lo = N3.frac (307006559361) (2199023255552) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G038082P06.l.hi = N3.frac (153503279697) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G038082P06.a.lo = N3.frac (-1646490989127) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G038082P06.a.hi = N3.frac (-1646490989125) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G038082PE.getD 6 dflt).g.lo = q11EdgeS005G038082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G038082PE.getD 6 dflt).g.lo = N3.frac (236533978981) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G038082PE.getD 6 dflt).g.hi = q11EdgeS005G038082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G038082PE.getD 6 dflt).g.hi = N3.frac (118266989493) (137438953472) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G038082PE.getD 6 dflt).l.lo = q11EdgeS005G038082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G038082PE.getD 6 dflt).l.lo = N3.frac (307006559361) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G038082PE.getD 6 dflt).l.hi = q11EdgeS005G038082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G038082PE.getD 6 dflt).l.hi = N3.frac (153503279697) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G038082PE.getD 6 dflt).a.lo = q11EdgeS005G038082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G038082PE.getD 6 dflt).a.lo = N3.frac (-1646490989127) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G038082PE.getD 6 dflt).a.hi = q11EdgeS005G038082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G038082PE.getD 6 dflt).a.hi = N3.frac (-1646490989125) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-17353031581173900000 : Int) * (153503279697 : Int) * (6340503600464613374784440369152 : Int) = (-83242101887369104103009634375 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) = N3.frac (-83242101887369104103009634375) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-17353031581173900000 : Int) * (307006559361 : Int) * (12681007200929226749568880738304 : Int) = (-166484203756842894387933684375 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) = N3.frac (-166484203756842894387933684375) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-42143543671795064083581 : Int) * (-1646490989125 : Int) * (1623168921718941023944816734502912 : Int) = (2775558596216259577090721694482265 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi) = N3.frac (2775558596216259577090721694482265) (1623168921718941023944816734502912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-42143543671795064083581 : Int) * (-1646490989127 : Int) * (40579223042973525598620418362572800 : Int) = (69388964905490776514611632490223787 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo) = N3.frac (69388964905490776514611632490223787) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-83242101887369104103009634375 : Int) * 1623168921718941023944816734502912 + (2775558596216259577090721694482265 : Int) * 6340503600464613374784440369152) * (1623168921718941023944816734502912 : Int) = (2754248618133093086440351228082265 : Int) * 6340503600464613374784440369152 * 1623168921718941023944816734502912 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) = N3.frac (2754248618133093086440351228082265) (1623168921718941023944816734502912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-166484203756842894387933684375 : Int) * 40579223042973525598620418362572800 + (69388964905490776514611632490223787 : Int) * 12681007200929226749568880738304) * (40579223042973525598620418362572800 : Int) = (68856215453468879252570244700223787 : Int) * 12681007200929226749568880738304 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) = N3.frac (68856215453468879252570244700223787) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G038082P07.g.lo = N3.frac (229937936683) (274877906944) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G038082P07.g.hi = N3.frac (919751746735) (1099511627776) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G038082P07.l.lo = N3.frac (533421112935) (2199023255552) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G038082P07.l.hi = N3.frac (266710556469) (1099511627776) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G038082P07.a.lo = N3.frac (-103399415207) (68719476736) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G038082P07.a.hi = N3.frac (-827195321655) (549755813888) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G038082PE.getD 7 dflt).g.lo = q11EdgeS005G038082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G038082PE.getD 7 dflt).g.lo = N3.frac (229937936683) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G038082PE.getD 7 dflt).g.hi = q11EdgeS005G038082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G038082PE.getD 7 dflt).g.hi = N3.frac (919751746735) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G038082PE.getD 7 dflt).l.lo = q11EdgeS005G038082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G038082PE.getD 7 dflt).l.lo = N3.frac (533421112935) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G038082PE.getD 7 dflt).l.hi = q11EdgeS005G038082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G038082PE.getD 7 dflt).l.hi = N3.frac (266710556469) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G038082PE.getD 7 dflt).a.lo = q11EdgeS005G038082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G038082PE.getD 7 dflt).a.lo = N3.frac (-103399415207) (68719476736) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G038082PE.getD 7 dflt).a.hi = q11EdgeS005G038082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G038082PE.getD 7 dflt).a.hi = N3.frac (-827195321655) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-17353031581173900000 : Int) * (266710556469 : Int) * (6340503600464613374784440369152 : Int) = (-144632397169969431664342471875 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) = N3.frac (-144632397169969431664342471875) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-17353031581173900000 : Int) * (533421112935 : Int) * (12681007200929226749568880738304 : Int) = (-289264794338312016617949890625 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) = N3.frac (-289264794338312016617949890625) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-42143543671795064083581 : Int) * (-827195321655 : Int) * (4057922304297352559862041836257280 : Int) = (6972188432654411557171824619849311 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi) = N3.frac (6972188432654411557171824619849311) (4057922304297352559862041836257280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (2536201440185845349913776147660800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-42143543671795064083581 : Int) * (-103399415207 : Int) * (2536201440185845349913776147660800 : Int) = (4357617770414275166191364770416267 : Int) * 36906588359646344177800 * 68719476736 := by decide +kernel
  have hBridge398 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo) = N3.frac (4357617770414275166191364770416267) (2536201440185845349913776147660800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-144632397169969431664342471875 : Int) * 4057922304297352559862041836257280 + (6972188432654411557171824619849311 : Int) * 6340503600464613374784440369152) * (4057922304297352559862041836257280 : Int) = (6879623698465631120906645437849311 : Int) * 6340503600464613374784440369152 * 4057922304297352559862041836257280 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) = N3.frac (6879623698465631120906645437849311) (4057922304297352559862041836257280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (2536201440185845349913776147660800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (195092418475834257685675088281600 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-289264794338312016617949890625 : Int) * 2536201440185845349913776147660800 + (4357617770414275166191364770416267 : Int) * 12681007200929226749568880738304) * (195092418475834257685675088281600 : Int) = (330751139349739443297521137868559 : Int) * 12681007200929226749568880738304 * 2536201440185845349913776147660800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) = N3.frac (330751139349739443297521137868559) (195092418475834257685675088281600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G038082P08.g.lo = N3.frac (219974082519) (274877906944) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G038082P08.g.hi = N3.frac (439948165039) (549755813888) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G038082P08.l.lo = N3.frac (738769487075) (2199023255552) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G038082P08.l.hi = N3.frac (738769487077) (2199023255552) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G038082P08.a.lo = N3.frac (-1660882010329) (1099511627776) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G038082P08.a.hi = N3.frac (-1660882010327) (1099511627776) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G038082PE.getD 8 dflt).g.lo = q11EdgeS005G038082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G038082PE.getD 8 dflt).g.lo = N3.frac (219974082519) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G038082PE.getD 8 dflt).g.hi = q11EdgeS005G038082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G038082PE.getD 8 dflt).g.hi = N3.frac (439948165039) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G038082PE.getD 8 dflt).l.lo = q11EdgeS005G038082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G038082PE.getD 8 dflt).l.lo = N3.frac (738769487075) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G038082PE.getD 8 dflt).l.hi = q11EdgeS005G038082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G038082PE.getD 8 dflt).l.hi = N3.frac (738769487077) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G038082PE.getD 8 dflt).a.lo = q11EdgeS005G038082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G038082PE.getD 8 dflt).a.lo = N3.frac (-1660882010329) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G038082PE.getD 8 dflt).a.hi = q11EdgeS005G038082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G038082PE.getD 8 dflt).a.hi = N3.frac (-1660882010327) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-17353031581173900000 : Int) * (738769487077 : Int) * (12681007200929226749568880738304 : Int) = (-400621570014213262266865321875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) = N3.frac (-400621570014213262266865321875) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-17353031581173900000 : Int) * (738769487075 : Int) * (12681007200929226749568880738304 : Int) = (-400621570013128697793041953125 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) = N3.frac (-400621570013128697793041953125) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-42143543671795064083581 : Int) * (-1660882010327 : Int) * (40579223042973525598620418362572800 : Int) = (69995453535914705123893805233140987 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi) = N3.frac (69995453535914705123893805233140987) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-42143543671795064083581 : Int) * (-1660882010329 : Int) * (40579223042973525598620418362572800 : Int) = (69995453535998992211237395361308149 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo) = N3.frac (69995453535998992211237395361308149) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-400621570014213262266865321875 : Int) * 40579223042973525598620418362572800 + (69995453535914705123893805233140987 : Int) * 12681007200929226749568880738304) * (40579223042973525598620418362572800 : Int) = (68713464511869222684639836203140987 : Int) * 12681007200929226749568880738304 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi)) = N3.frac (68713464511869222684639836203140987) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-400621570013128697793041953125 : Int) * 40579223042973525598620418362572800 + (69995453535998992211237395361308149 : Int) * 12681007200929226749568880738304) * (40579223042973525598620418362572800 : Int) = (68713464511956980378299661111308149 : Int) * 12681007200929226749568880738304 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo)) = N3.frac (68713464511956980378299661111308149) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G038082F00.g.lo = N3.frac (-658043744987) (1099511627776) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G038082F00.g.hi = N3.frac (-329021872493) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G038082F00.l.lo = N3.frac (-556843870145) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G038082F00.l.hi = N3.frac (-1113687740289) (1099511627776) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G038082F00.a.lo = N3.frac (183718622897) (137438953472) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G038082F00.a.hi = N3.frac (734874491589) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G038082FE.getD 0 dflt).g.lo = q11EdgeS005G038082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G038082FE.getD 0 dflt).g.lo = N3.frac (-658043744987) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G038082FE.getD 0 dflt).g.hi = q11EdgeS005G038082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G038082FE.getD 0 dflt).g.hi = N3.frac (-329021872493) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G038082FE.getD 0 dflt).l.lo = q11EdgeS005G038082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G038082FE.getD 0 dflt).l.lo = N3.frac (-556843870145) (549755813888) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G038082FE.getD 0 dflt).l.hi = q11EdgeS005G038082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G038082FE.getD 0 dflt).l.hi = N3.frac (-1113687740289) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G038082FE.getD 0 dflt).a.lo = q11EdgeS005G038082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G038082FE.getD 0 dflt).a.lo = N3.frac (183718622897) (137438953472) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G038082FE.getD 0 dflt).a.hi = q11EdgeS005G038082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G038082FE.getD 0 dflt).a.hi = N3.frac (734874491589) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-17353031581173900000 : Int) * (-1113687740289 : Int) * (6340503600464613374784440369152 : Int) = (603933079025037917654539284375 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) = N3.frac (603933079025037917654539284375) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-17353031581173900000 : Int) * (-556843870145 : Int) * (3170251800232306687392220184576 : Int) = (301966539512790099945725484375 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge484 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) = N3.frac (301966539512790099945725484375) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-42143543671795064083581 : Int) * (734874491589 : Int) * (20289611521486762799310209181286400 : Int) = (-30970215229569215997421261577500209 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi) = N3.frac (-30970215229569215997421261577500209) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-42143543671795064083581 : Int) * (183718622897 : Int) * (5072402880371690699827552295321600 : Int) = (-7742553807381768113437366628354157 : Int) * 36906588359646344177800 * 137438953472 := by decide +kernel
  have hBridge494 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo) = N3.frac (-7742553807381768113437366628354157) (5072402880371690699827552295321600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((603933079025037917654539284375 : Int) * 20289611521486762799310209181286400 + (-30970215229569215997421261577500209 : Int) * 6340503600464613374784440369152) * (20289611521486762799310209181286400 : Int) = (-29037629376689094660926735867500209 : Int) * 6340503600464613374784440369152 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) = N3.frac (-29037629376689094660926735867500209) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((301966539512790099945725484375 : Int) * 5072402880371690699827552295321600 + (-7742553807381768113437366628354157 : Int) * 3170251800232306687392220184576) * (5072402880371690699827552295321600 : Int) = (-7259407344161303953524205853354157 : Int) * 3170251800232306687392220184576 * 5072402880371690699827552295321600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) = N3.frac (-7259407344161303953524205853354157) (5072402880371690699827552295321600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G038082F01.g.lo = N3.frac (-223801399005) (274877906944) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G038082F01.g.hi = N3.frac (-895205596017) (1099511627776) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G038082F01.l.lo = N3.frac (669498187345) (2199023255552) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G038082F01.l.hi = N3.frac (167374546837) (549755813888) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G038082F01.a.lo = N3.frac (829379952623) (549755813888) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G038082F01.a.hi = N3.frac (51836247039) (34359738368) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G038082FE.getD 1 dflt).g.lo = q11EdgeS005G038082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G038082FE.getD 1 dflt).g.lo = N3.frac (-223801399005) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G038082FE.getD 1 dflt).g.hi = q11EdgeS005G038082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G038082FE.getD 1 dflt).g.hi = N3.frac (-895205596017) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G038082FE.getD 1 dflt).l.lo = q11EdgeS005G038082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G038082FE.getD 1 dflt).l.lo = N3.frac (669498187345) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G038082FE.getD 1 dflt).l.hi = q11EdgeS005G038082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G038082FE.getD 1 dflt).l.hi = N3.frac (167374546837) (549755813888) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G038082FE.getD 1 dflt).a.lo = q11EdgeS005G038082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G038082FE.getD 1 dflt).a.lo = N3.frac (829379952623) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G038082FE.getD 1 dflt).a.hi = q11EdgeS005G038082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G038082FE.getD 1 dflt).a.hi = N3.frac (51836247039) (34359738368) := hBridge521.trans hBridge510
  have hInt523 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-17353031581173900000 : Int) * (167374546837 : Int) * (3170251800232306687392220184576 : Int) = (-90764243660847846655998571875 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge527 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) = N3.frac (-90764243660847846655998571875) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (975462092379171288428375441408 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-17353031581173900000 : Int) * (669498187345 : Int) * (975462092379171288428375441408 : Int) = (-27927459587828041531789171875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) = N3.frac (-27927459587828041531789171875) (975462092379171288428375441408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1268100720092922674956888073830400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-42143543671795064083581 : Int) * (51836247039 : Int) * (1268100720092922674956888073830400 : Int) = (-2184563140870054078417340859766659 : Int) * 36906588359646344177800 * 34359738368 := by decide +kernel
  have hBridge537 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi) = N3.frac (-2184563140870054078417340859766659) (1268100720092922674956888073830400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-42143543671795064083581 : Int) * (829379952623 : Int) * (20289611521486762799310209181286400 : Int) = (-34953010253878721711005658692182963 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo) = N3.frac (-34953010253878721711005658692182963) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1268100720092922674956888073830400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1268100720092922674956888073830400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-90764243660847846655998571875 : Int) * 1268100720092922674956888073830400 + (-2184563140870054078417340859766659 : Int) * 3170251800232306687392220184576) * (1268100720092922674956888073830400 : Int) = (-2220868838334393217079740288516659 : Int) * 3170251800232306687392220184576 * 1268100720092922674956888073830400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) = N3.frac (-2220868838334393217079740288516659) (1268100720092922674956888073830400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (975462092379171288428375441408 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-27927459587828041531789171875 : Int) * 20289611521486762799310209181286400 + (-34953010253878721711005658692182963 : Int) * 975462092379171288428375441408) * (20289611521486762799310209181286400 : Int) = (-35533901413305544974866873467182963 : Int) * 975462092379171288428375441408 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) = N3.frac (-35533901413305544974866873467182963) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G038082F02.g.lo = N3.frac (-229281124467) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G038082F02.g.hi = N3.frac (-229281123243) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G038082F02.l.lo = N3.frac (1883338755609) (2199023255552) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G038082F02.l.hi = N3.frac (235417344581) (274877906944) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G038082F02.a.lo = N3.frac (1687770304833) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G038082F02.a.hi = N3.frac (1687770304835) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G038082FE.getD 2 dflt).g.lo = q11EdgeS005G038082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G038082FE.getD 2 dflt).g.lo = N3.frac (-229281124467) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G038082FE.getD 2 dflt).g.hi = q11EdgeS005G038082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G038082FE.getD 2 dflt).g.hi = N3.frac (-229281123243) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G038082FE.getD 2 dflt).l.lo = q11EdgeS005G038082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G038082FE.getD 2 dflt).l.lo = N3.frac (1883338755609) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G038082FE.getD 2 dflt).l.hi = q11EdgeS005G038082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G038082FE.getD 2 dflt).l.hi = N3.frac (235417344581) (274877906944) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G038082FE.getD 2 dflt).a.lo = q11EdgeS005G038082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G038082FE.getD 2 dflt).a.lo = N3.frac (1687770304833) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G038082FE.getD 2 dflt).a.hi = q11EdgeS005G038082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G038082FE.getD 2 dflt).a.hi = N3.frac (1687770304835) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-17353031581173900000 : Int) * (235417344581 : Int) * (1585125900116153343696110092288 : Int) = (-127662644227193477774488621875 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge575 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) = N3.frac (-127662644227193477774488621875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-17353031581173900000 : Int) * (1883338755609 : Int) * (12681007200929226749568880738304 : Int) = (-1021301153254116578044668909375 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) = N3.frac (-1021301153254116578044668909375) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-42143543671795064083581 : Int) * (1687770304835 : Int) * (8115844608594705119724083672514560 : Int) = (-14225724309954538099998772857682827 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi) = N3.frac (-14225724309954538099998772857682827) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-42143543671795064083581 : Int) * (1687770304833 : Int) * (40579223042973525598620418362572800 : Int) = (-71128621549688403412650274160246973 : Int) * 36906588359646344177800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo) = N3.frac (-71128621549688403412650274160246973) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-127662644227193477774488621875 : Int) * 8115844608594705119724083672514560 + (-14225724309954538099998772857682827 : Int) * 1585125900116153343696110092288) * (8115844608594705119724083672514560 : Int) = (-14879357048397768706204154601682827 : Int) * 1585125900116153343696110092288 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) = N3.frac (-14879357048397768706204154601682827) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-1021301153254116578044668909375 : Int) * 40579223042973525598620418362572800 + (-71128621549688403412650274160246973 : Int) * 12681007200929226749568880738304) * (40579223042973525598620418362572800 : Int) = (-74396785240101576462393214670246973 : Int) * 12681007200929226749568880738304 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) = N3.frac (-74396785240101576462393214670246973) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G038082F03.g.lo = N3.frac (918330727999) (1099511627776) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G038082F03.g.hi = N3.frac (918330729043) (1099511627776) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G038082F03.l.lo = N3.frac (2661366733371) (2199023255552) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G038082F03.l.hi = N3.frac (2661366733993) (2199023255552) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G038082F03.a.lo = N3.frac (424873934779) (274877906944) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G038082F03.a.hi = N3.frac (849747869559) (549755813888) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G038082FE.getD 3 dflt).g.lo = q11EdgeS005G038082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G038082FE.getD 3 dflt).g.lo = N3.frac (918330727999) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G038082FE.getD 3 dflt).g.hi = q11EdgeS005G038082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G038082FE.getD 3 dflt).g.hi = N3.frac (918330729043) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G038082FE.getD 3 dflt).l.lo = q11EdgeS005G038082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G038082FE.getD 3 dflt).l.lo = N3.frac (2661366733371) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G038082FE.getD 3 dflt).l.hi = q11EdgeS005G038082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G038082FE.getD 3 dflt).l.hi = N3.frac (2661366733993) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G038082FE.getD 3 dflt).a.lo = q11EdgeS005G038082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G038082FE.getD 3 dflt).a.lo = N3.frac (424873934779) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G038082FE.getD 3 dflt).a.hi = q11EdgeS005G038082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G038082FE.getD 3 dflt).a.hi = N3.frac (849747869559) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-17353031581173900000 : Int) * (2661366733993 : Int) * (12681007200929226749568880738304 : Int) = (-1443211905752067715874199459375 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) = N3.frac (-1443211905752067715874199459375) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-17353031581173900000 : Int) * (2661366733371 : Int) * (12681007200929226749568880738304 : Int) = (-1443211905414768164515131778125 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) = N3.frac (-1443211905414768164515131778125) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-42143543671795064083581 : Int) * (849747869559 : Int) * (20289611521486762799310209181286400 : Int) = (-35811386450774532022274833461610779 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi) = N3.frac (-35811386450774532022274833461610779) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-42143543671795064083581 : Int) * (424873934779 : Int) * (10144805760743381399655104590643200 : Int) = (-17905693225366194239301519198763599 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo) = N3.frac (-17905693225366194239301519198763599) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-1443211905752067715874199459375 : Int) * 20289611521486762799310209181286400 + (-35811386450774532022274833461610779 : Int) * 12681007200929226749568880738304) * (20289611521486762799310209181286400 : Int) = (-38120525499977840367673552596610779 : Int) * 12681007200929226749568880738304 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) = N3.frac (-38120525499977840367673552596610779) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-1443211905414768164515131778125 : Int) * 10144805760743381399655104590643200 + (-17905693225366194239301519198763599 : Int) * 12681007200929226749568880738304) * (10144805760743381399655104590643200 : Int) = (-19060262749698008770913624621263599 : Int) * 12681007200929226749568880738304 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) = N3.frac (-19060262749698008770913624621263599) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G038082F04.g.lo = N3.frac (1199325181073) (549755813888) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G038082F04.g.hi = N3.frac (2398650362151) (1099511627776) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G038082F04.l.lo = N3.frac (3235011646275) (2199023255552) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G038082F04.l.hi = N3.frac (3235011646277) (2199023255552) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G038082F04.a.lo = N3.frac (426459249445) (274877906944) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G038082F04.a.hi = N3.frac (852918498891) (549755813888) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G038082FE.getD 4 dflt).g.lo = q11EdgeS005G038082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G038082FE.getD 4 dflt).g.lo = N3.frac (1199325181073) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G038082FE.getD 4 dflt).g.hi = q11EdgeS005G038082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G038082FE.getD 4 dflt).g.hi = N3.frac (2398650362151) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G038082FE.getD 4 dflt).l.lo = q11EdgeS005G038082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G038082FE.getD 4 dflt).l.lo = N3.frac (3235011646275) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G038082FE.getD 4 dflt).l.hi = q11EdgeS005G038082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G038082FE.getD 4 dflt).l.hi = N3.frac (3235011646277) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G038082FE.getD 4 dflt).a.lo = q11EdgeS005G038082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G038082FE.getD 4 dflt).a.lo = N3.frac (426459249445) (274877906944) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G038082FE.getD 4 dflt).a.hi = q11EdgeS005G038082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G038082FE.getD 4 dflt).a.hi = N3.frac (852918498891) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-17353031581173900000 : Int) * (3235011646277 : Int) * (12681007200929226749568880738304 : Int) = (-1754289351978442206225767821875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) = N3.frac (-1754289351978442206225767821875) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-17353031581173900000 : Int) * (3235011646275 : Int) * (12681007200929226749568880738304 : Int) = (-1754289351977357641751944453125 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) = N3.frac (-1754289351977357641751944453125) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-42143543671795064083581 : Int) * (852918498891 : Int) * (20289611521486762799310209181286400 : Int) = (-35945008006494748433551055079808671 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi) = N3.frac (-35945008006494748433551055079808671) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (2028961152148676279931020918128640 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-42143543671795064083581 : Int) * (426459249445 : Int) * (2028961152148676279931020918128640 : Int) = (-3594500800645260488987926001572509 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge686 : (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo) = N3.frac (-3594500800645260488987926001572509) (2028961152148676279931020918128640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1560739347806674061485400706252800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-1754289351978442206225767821875 : Int) * 20289611521486762799310209181286400 + (-35945008006494748433551055079808671 : Int) * 12681007200929226749568880738304) * (1560739347806674061485400706252800 : Int) = (-2980913151512327381808637199600667 : Int) * 12681007200929226749568880738304 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) = N3.frac (-2980913151512327381808637199600667) (1560739347806674061485400706252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (2028961152148676279931020918128640 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (156073934780667406148540070625280 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-1754289351977357641751944453125 : Int) * 2028961152148676279931020918128640 + (-3594500800645260488987926001572509 : Int) * 12681007200929226749568880738304) * (156073934780667406148540070625280 : Int) = (-298091315150895208589864393390193 : Int) * 12681007200929226749568880738304 * 2028961152148676279931020918128640 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) = N3.frac (-298091315150895208589864393390193) (156073934780667406148540070625280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G038082E0.g.lo = N3.frac (350774693037) (1099511627776) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G038082E0.g.hi = N3.frac (175387346519) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G038082E0.l.lo = N3.frac (-1953514606135) (1099511627776) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G038082E0.l.hi = N3.frac (-976757303067) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G038082E0.a.lo = N3.frac (-577072969443) (549755813888) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G038082E0.a.hi = N3.frac (-288536484721) (274877906944) := by simp only [q11EdgeS005G038082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (243865523094792822107093860352 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-17353031581173900000 : Int) * (-976757303067 : Int) * (243865523094792822107093860352 : Int) = (40744471940538214552717190625 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) = N3.frac (40744471940538214552717190625) (243865523094792822107093860352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-17353031581173900000 : Int) * (-1953514606135 : Int) * (6340503600464613374784440369152 : Int) = (1059356270454535860607558640625 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) = N3.frac (1059356270454535860607558640625) (6340503600464613374784440369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-42143543671795064083581 : Int) * (-288536484721 : Int) * (10144805760743381399655104590643200 : Int) = (12159949944745692746595385073465901 : Int) * 36906588359646344177800 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi) = N3.frac (12159949944745692746595385073465901) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-42143543671795064083581 : Int) * (-577072969443 : Int) * (20289611521486762799310209181286400 : Int) = (24319899889533529036862565211015383 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo) = N3.frac (24319899889533529036862565211015383) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (243865523094792822107093860352 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((40744471940538214552717190625 : Int) * 10144805760743381399655104590643200 + (12159949944745692746595385073465901 : Int) * 243865523094792822107093860352) * (10144805760743381399655104590643200 : Int) = (13854919977472082471988420203465901 : Int) * 243865523094792822107093860352 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) = N3.frac (13854919977472082471988420203465901) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (6340503600464613374784440369152 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((1059356270454535860607558640625 : Int) * 20289611521486762799310209181286400 + (24319899889533529036862565211015383 : Int) * 6340503600464613374784440369152) * (20289611521486762799310209181286400 : Int) = (27709839954988043790806752861015383 : Int) * 6340503600464613374784440369152 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) = N3.frac (27709839954988043790806752861015383) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G038082E2.g.lo = N3.frac (413505987339) (1099511627776) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G038082E2.g.hi = N3.frac (206752993671) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G038082E2.l.lo = N3.frac (420408116431) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G038082E2.l.hi = N3.frac (1681632465725) (2199023255552) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G038082E2.a.lo = N3.frac (-841994721721) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G038082E2.a.hi = N3.frac (-105249340215) (68719476736) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-17353031581173900000 : Int) * (1681632465725 : Int) * (12681007200929226749568880738304 : Int) = (-911919415176664404594205546875 : Int) * 184532941798231720889 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) = N3.frac (-911919415176664404594205546875) (12681007200929226749568880738304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-17353031581173900000 : Int) * (420408116431 : Int) * (3170251800232306687392220184576 : Int) = (-227979853794030530589323465625 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge748 : (q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) = N3.frac (-227979853794030530589323465625) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (507240288037169069982755229532160 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-42143543671795064083581 : Int) * (-105249340215 : Int) * (507240288037169069982755229532160 : Int) = (887116033155693799898108772901983 : Int) * 36906588359646344177800 * 68719476736 := by decide +kernel
  have hBridge753 : (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi) = N3.frac (887116033155693799898108772901983) (507240288037169069982755229532160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-42143543671795064083581 : Int) * (-841994721721 : Int) * (20289611521486762799310209181286400 : Int) = (35484641326269895539596145980162901 : Int) * 36906588359646344177800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo) = N3.frac (35484641326269895539596145980162901) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (12681007200929226749568880738304 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (507240288037169069982755229532160 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (507240288037169069982755229532160 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-911919415176664404594205546875 : Int) * 507240288037169069982755229532160 + (887116033155693799898108772901983 : Int) * 12681007200929226749568880738304) * (507240288037169069982755229532160 : Int) = (850639256548627223714340551026983 : Int) * 12681007200929226749568880738304 * 507240288037169069982755229532160 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)) = N3.frac (850639256548627223714340551026983) (507240288037169069982755229532160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-227979853794030530589323465625 : Int) * 20289611521486762799310209181286400 + (35484641326269895539596145980162901 : Int) * 3170251800232306687392220184576) * (20289611521486762799310209181286400 : Int) = (34025570261988100143824475800162901 : Int) * 3170251800232306687392220184576 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)) = N3.frac (34025570261988100143824475800162901) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (126810072009292267495688807383040 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((207925615724550702689244332465223 : Int) * 4057922304297352559862041836257280 - (6780313305019609820724114252284283 : Int) * 126810072009292267495688807383040) * (4057922304297352559862041836257280 : Int) = (-126693601833987334668295613397147 : Int) * 126810072009292267495688807383040 * 4057922304297352559862041836257280 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))) = N3.frac (-126693601833987334668295613397147) (4057922304297352559862041836257280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((33268098515993682566585473023519261 : Int) * 10144805760743381399655104590643200 - (16950783262527085128395329403668917 : Int) * 20289611521486762799310209181286400) * (20289611521486762799310209181286400 : Int) = (-633468009060487690205185783818573 : Int) * 20289611521486762799310209181286400 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))) = N3.frac (-633468009060487690205185783818573) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-126693601833987334668295613397147 : Int) * (126810072009292267495688807383040000000000000 : Int) = (-295618404279303780892689764593343 : Int) * 93750000000 * 4057922304297352559862041836257280 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)))) = N3.frac (-295618404279303780892689764593343) (126810072009292267495688807383040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-633468009060487690205185783818573 : Int) * (634050360046461337478444036915200000000000000 : Int) = (-1478092021141137943812100162243337 : Int) * 93750000000 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)))) = N3.frac (-1478092021141137943812100162243337) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 126810072009292267495688807383040000000000000 + (-295618404279303780892689764593343 : Int) * 1) * (126810072009292267495688807383040000000000000 : Int) = (-295618404279303780892689764593343 : Int) * 1 * 126810072009292267495688807383040000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) = N3.frac (-295618404279303780892689764593343) (126810072009292267495688807383040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 634050360046461337478444036915200000000000000 + (-1478092021141137943812100162243337 : Int) * 1) * (634050360046461337478444036915200000000000000 : Int) = (-1478092021141137943812100162243337 : Int) * 1 * 634050360046461337478444036915200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) = N3.frac (-1478092021141137943812100162243337) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (780369673903337030742700353126400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((16950783262527085128395329403668917 : Int) * 780369673903337030742700353126400 - (1315696740808066052672199729505263 : Int) * 10144805760743381399655104590643200) * (5072402880371690699827552295321600 : Int) = (-76637183988886778171633539949751 : Int) * 10144805760743381399655104590643200 * 780369673903337030742700353126400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))) = N3.frac (-76637183988886778171633539949751) (5072402880371690699827552295321600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((6780313305019609820724114252284283 : Int) * 40579223042973525598620418362572800 - (68416230521889533501622765962022933 : Int) * 4057922304297352559862041836257280) * (40579223042973525598620418362572800 : Int) = (-613097471693435294381623439180103 : Int) * 4057922304297352559862041836257280 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))) = N3.frac (-613097471693435294381623439180103) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-76637183988886778171633539949751 : Int) * (1 : Int) = (0 : Int) * 1 * 5072402880371690699827552295321600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-613097471693435294381623439180103 : Int) * (1 : Int) = (0 : Int) * 1 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-295618404279303780892689764593343 : Int) * 1 + (0 : Int) * 126810072009292267495688807383040000000000000) * (126810072009292267495688807383040000000000000 : Int) = (-295618404279303780892689764593343 : Int) * 126810072009292267495688807383040000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) = N3.frac (-295618404279303780892689764593343) (126810072009292267495688807383040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-1478092021141137943812100162243337 : Int) * 1 + (0 : Int) * 634050360046461337478444036915200000000000000) * (634050360046461337478444036915200000000000000 : Int) = (-1478092021141137943812100162243337 : Int) * 634050360046461337478444036915200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) = N3.frac (-1478092021141137943812100162243337) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((68416230521889533501622765962022933 : Int) * 20289611521486762799310209181286400 - (34357547534454723179520869111966541 : Int) * 40579223042973525598620418362572800) * (40579223042973525598620418362572800 : Int) = (-298864547019912857418972261910149 : Int) * 40579223042973525598620418362572800 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))) = N3.frac (-298864547019912857418972261910149) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (780369673903337030742700353126400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (253620144018584534991377614766080 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((1315696740808066052672199729505263 : Int) * 253620144018584534991377614766080 - (429469344180135554158636958223537 : Int) * 780369673903337030742700353126400) * (10144805760743381399655104590643200 : Int) = (-74716136700563481606881845373061 : Int) * 780369673903337030742700353126400 * 253620144018584534991377614766080 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))) = N3.frac (-74716136700563481606881845373061) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (202896115214867627993102091812864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-298864547019912857418972261910149 : Int) * (202896115214867627993102091812864000000000000 : Int) = (-429180074605499698853923947456222210353899 : Int) * 15000000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)))) = N3.frac (-429180074605499698853923947456222210353899) (202896115214867627993102091812864000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (50724028803716906998275522953216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-74716136700563481606881845373061 : Int) * (50724028803716906998275522953216000000000000 : Int) = (-107295018573233441244686055294621070616811 : Int) * 15000000000 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)))) = N3.frac (-107295018573233441244686055294621070616811) (50724028803716906998275522953216000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (126810072009292267495688807383040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (202896115214867627993102091812864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (1014480576074338139965510459064320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-295618404279303780892689764593343 : Int) * 202896115214867627993102091812864000000000000 + (-429180074605499698853923947456222210353899 : Int) * 126810072009292267495688807383040000000000000) * (1014480576074338139965510459064320000000000000 : Int) = (-2145900375392445728504049984422629168516239 : Int) * 126810072009292267495688807383040000000000000 * 202896115214867627993102091812864000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) = N3.frac (-2145900375392445728504049984422629168516239) (1014480576074338139965510459064320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (50724028803716906998275522953216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-1478092021141137943812100162243337 : Int) * 50724028803716906998275522953216000000000000 + (-107295018573233441244686055294621070616811 : Int) * 634050360046461337478444036915200000000000000) * (1268100720092922674956888073830400000000000000 : Int) = (-2682375467287020073399427269989727089906949 : Int) * 634050360046461337478444036915200000000000000 * 50724028803716906998275522953216000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) = N3.frac (-2682375467287020073399427269989727089906949) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (253620144018584534991377614766080 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (3121478695613348122970801412505600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((429469344180135554158636958223537 : Int) * 3121478695613348122970801412505600 - (5295835404823788714851697709546653 : Int) * 253620144018584534991377614766080) * (40579223042973525598620418362572800 : Int) = (-130765193887564627690156908340569 : Int) * 253620144018584534991377614766080 * 3121478695613348122970801412505600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))) = N3.frac (-130765193887564627690156908340569) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((34357547534454723179520869111966541 : Int) * 40579223042973525598620418362572800 - (68845860262619760296254127925939327 : Int) * 20289611521486762799310209181286400) * (8115844608594705119724083672514560 : Int) = (-26153038742062787442477940401249 : Int) * 20289611521486762799310209181286400 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))) = N3.frac (-26153038742062787442477940401249) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-130765193887564627690156908340569 : Int) * (5072402880371690699827552295321600000000000000 : Int) = (-9020145349869834996585059661402576813135667 : Int) * 375000000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)))) = N3.frac (-9020145349869834996585059661402576813135667) (5072402880371690699827552295321600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (1014480576074338139965510459064320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-26153038742062787442477940401249 : Int) * (1014480576074338139965510459064320000000000000 : Int) = (-1804029067528626700507891452602970350208907 : Int) * 375000000000 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)))) = N3.frac (-1804029067528626700507891452602970350208907) (1014480576074338139965510459064320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (1014480576074338139965510459064320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (2536201440185845349913776147660800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-2145900375392445728504049984422629168516239 : Int) * 5072402880371690699827552295321600000000000000 + (-9020145349869834996585059661402576813135667 : Int) * 1014480576074338139965510459064320000000000000) * (2536201440185845349913776147660800000000000000 : Int) = (-9874823613416031819552654791757861327858431 : Int) * 1014480576074338139965510459064320000000000000 * 5072402880371690699827552295321600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) = N3.frac (-9874823613416031819552654791757861327858431) (2536201440185845349913776147660800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (1014480576074338139965510459064320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (390184836951668515371350176563200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-2682375467287020073399427269989727089906949 : Int) * 1014480576074338139965510459064320000000000000 + (-1804029067528626700507891452602970350208907 : Int) * 1268100720092922674956888073830400000000000000) * (390184836951668515371350176563200000000000000 : Int) = (-1519203631291631830472089718690289239282487 : Int) * 1268100720092922674956888073830400000000000000 * 1014480576074338139965510459064320000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) = N3.frac (-1519203631291631830472089718690289239282487) (390184836951668515371350176563200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (811584460859470511972408367251456 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((68845860262619760296254127925939327 : Int) * 811584460859470511972408367251456 - (1377602005612042637151590551718859 : Int) * 40579223042973525598620418362572800) * (40579223042973525598620418362572800 : Int) = (-34240017982371561325399660003623 : Int) * 40579223042973525598620418362572800 * 811584460859470511972408367251456 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))) = N3.frac (-34240017982371561325399660003623) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (3121478695613348122970801412505600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((5295835404823788714851697709546653 : Int) * 10144805760743381399655104590643200 - (17220025070128593540979925669443947 : Int) * 3121478695613348122970801412505600) * (40579223042973525598620418362572800 : Int) = (-34240017805120870847632453669299 : Int) * 3121478695613348122970801412505600 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))) = N3.frac (-34240017805120870847632453669299) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (101448057607433813996551045906432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-34240017982371561325399660003623 : Int) * (101448057607433813996551045906432000000000000 : Int) = (-59544348131473341173065621256732304913817 : Int) * 7500000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)))) = N3.frac (-59544348131473341173065621256732304913817) (101448057607433813996551045906432000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (101448057607433813996551045906432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-34240017805120870847632453669299 : Int) * (101448057607433813996551045906432000000000000 : Int) = (-59544347823229437043515921251583718673421 : Int) * 7500000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)))) = N3.frac (-59544347823229437043515921251583718673421) (101448057607433813996551045906432000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (2536201440185845349913776147660800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (101448057607433813996551045906432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (158512590011615334369611009228800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-9874823613416031819552654791757861327858431 : Int) * 101448057607433813996551045906432000000000000 + (-59544348131473341173065621256732304913817 : Int) * 2536201440185845349913776147660800000000000000) * (158512590011615334369611009228800000000000000 : Int) = (-710214519793929084304955957698510559418991 : Int) * 2536201440185845349913776147660800000000000000 * 101448057607433813996551045906432000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) = N3.frac (-710214519793929084304955957698510559418991) (158512590011615334369611009228800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (390184836951668515371350176563200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (101448057607433813996551045906432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-1519203631291631830472089718690289239282487 : Int) * 101448057607433813996551045906432000000000000 + (-59544347823229437043515921251583718673421 : Int) * 390184836951668515371350176563200000000000000) * (5072402880371690699827552295321600000000000000 : Int) = (-22726864597952685648312962405552946044343381 : Int) * 390184836951668515371350176563200000000000000 * 101448057607433813996551045906432000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) = N3.frac (-22726864597952685648312962405552946044343381) (5072402880371690699827552295321600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((17220025070128593540979925669443947 : Int) * 40579223042973525598620418362572800 - (68856215453468879252570244700223787 : Int) * 10144805760743381399655104590643200) * (40579223042973525598620418362572800 : Int) = (23884827045494911349457977552001 : Int) * 10144805760743381399655104590643200 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))) = N3.frac (23884827045494911349457977552001) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (811584460859470511972408367251456 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((1377602005612042637151590551718859 : Int) * 1623168921718941023944816734502912 - (2754248618133093086440351228082265 : Int) * 811584460859470511972408367251456) * (1623168921718941023944816734502912 : Int) = (955393090992187862829875355453 : Int) * 811584460859470511972408367251456 * 1623168921718941023944816734502912 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))) = N3.frac (955393090992187862829875355453) (1623168921718941023944816734502912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (23884827045494911349457977552001 : Int) * (1268100720092922674956888073830400000000000000 : Int) = (640230412661009951448655901157019482271177 : Int) * 93750000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)))) = N3.frac (640230412661009951448655901157019482271177) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (50724028803716906998275522953216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (955393090992187862829875355453 : Int) * (50724028803716906998275522953216000000000000 : Int) = (25609216752305437214048398579561842766181 : Int) * 93750000000 * 1623168921718941023944816734502912 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)))) = N3.frac (25609216752305437214048398579561842766181) (50724028803716906998275522953216000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (158512590011615334369611009228800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-710214519793929084304955957698510559418991 : Int) * 1268100720092922674956888073830400000000000000 + (640230412661009951448655901157019482271177 : Int) * 158512590011615334369611009228800000000000000) * (1268100720092922674956888073830400000000000000 : Int) = (-5041485745690422722990991760431064993080751 : Int) * 158512590011615334369611009228800000000000000 * 1268100720092922674956888073830400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) = N3.frac (-5041485745690422722990991760431064993080751) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (50724028803716906998275522953216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-22726864597952685648312962405552946044343381 : Int) * 50724028803716906998275522953216000000000000 + (25609216752305437214048398579561842766181 : Int) * 5072402880371690699827552295321600000000000000) * (5072402880371690699827552295321600000000000000 : Int) = (-20165942922722141926908122547596761767725281 : Int) * 5072402880371690699827552295321600000000000000 * 50724028803716906998275522953216000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) = N3.frac (-20165942922722141926908122547596761767725281) (5072402880371690699827552295321600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (1623168921718941023944816734502912 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (195092418475834257685675088281600 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((2754248618133093086440351228082265 : Int) * 195092418475834257685675088281600 - (330751139349739443297521137868559 : Int) * 1623168921718941023944816734502912) * (40579223042973525598620418362572800 : Int) = (59978468581522955124384025396353 : Int) * 1623168921718941023944816734502912 * 195092418475834257685675088281600 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))) = N3.frac (59978468581522955124384025396353) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((68856215453468879252570244700223787 : Int) * 4057922304297352559862041836257280 - (6879623698465631120906645437849311 : Int) * 40579223042973525598620418362572800) * (40579223042973525598620418362572800 : Int) = (59978468812568043503790321730677 : Int) * 40579223042973525598620418362572800 * 4057922304297352559862041836257280 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))) = N3.frac (59978468812568043503790321730677) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (59978468581522955124384025396353 : Int) * (1268100720092922674956888073830400000000000000 : Int) = (1874327143152599524776493141927903241534549 : Int) * 93750000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)))) = N3.frac (1874327143152599524776493141927903241534549) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (59978468812568043503790321730677 : Int) * (1268100720092922674956888073830400000000000000 : Int) = (1874327150372758536555924872915726142756441 : Int) * 93750000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)))) = N3.frac (1874327150372758536555924872915726142756441) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-5041485745690422722990991760431064993080751 : Int) * 1268100720092922674956888073830400000000000000 + (1874327143152599524776493141927903241534549 : Int) * 1268100720092922674956888073830400000000000000) * (634050360046461337478444036915200000000000000 : Int) = (-1583579301268911599107249309251580875773101 : Int) * 1268100720092922674956888073830400000000000000 * 1268100720092922674956888073830400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) = N3.frac (-1583579301268911599107249309251580875773101) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-20165942922722141926908122547596761767725281 : Int) * 1268100720092922674956888073830400000000000000 + (1874327150372758536555924872915726142756441 : Int) * 5072402880371690699827552295321600000000000000) * (5072402880371690699827552295321600000000000000 : Int) = (-12668634321231107780684423055933857196699517 : Int) * 5072402880371690699827552295321600000000000000 * 1268100720092922674956888073830400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) = N3.frac (-12668634321231107780684423055933857196699517) (5072402880371690699827552295321600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (4057922304297352559862041836257280 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((6879623698465631120906645437849311 : Int) * 40579223042973525598620418362572800 - (68713464511956980378299661111308149 : Int) * 4057922304297352559862041836257280) * (40579223042973525598620418362572800 : Int) = (82772472699330830766793267184961 : Int) * 4057922304297352559862041836257280 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) = N3.frac (82772472699330830766793267184961) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (195092418475834257685675088281600 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((330751139349739443297521137868559 : Int) * 40579223042973525598620418362572800 - (68713464511869222684639836203140987 : Int) * 195092418475834257685675088281600) * (8115844608594705119724083672514560 : Int) = (16554494575316304248912094703857 : Int) * 195092418475834257685675088281600 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) = N3.frac (16554494575316304248912094703857) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (82772472699330830766793267184961 : Int) * (1268100720092922674956888073830400000000000000 : Int) = (2586639771826497637229179322607766827605013 : Int) * 93750000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo)))) = N3.frac (2586639771826497637229179322607766827605013) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (253620144018584534991377614766080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (16554494575316304248912094703857 : Int) * (253620144018584534991377614766080000000000000 : Int) = (517327955473116342920064191412560551765381 : Int) * 93750000000 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi)))) = N3.frac (517327955473116342920064191412560551765381) (253620144018584534991377614766080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1583579301268911599107249309251580875773101 : Int) * 1268100720092922674956888073830400000000000000 + (2586639771826497637229179322607766827605013 : Int) * 634050360046461337478444036915200000000000000) * (1268100720092922674956888073830400000000000000 : Int) = (-580518830711325560985319295895394923941189 : Int) * 634050360046461337478444036915200000000000000 * 1268100720092922674956888073830400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))))) = N3.frac (-580518830711325560985319295895394923941189) (1268100720092922674956888073830400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (253620144018584534991377614766080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-12668634321231107780684423055933857196699517 : Int) * 253620144018584534991377614766080000000000000 + (517327955473116342920064191412560551765381 : Int) * 5072402880371690699827552295321600000000000000) * (5072402880371690699827552295321600000000000000 : Int) = (-2322075211768780922283139227682646161391897 : Int) * 5072402880371690699827552295321600000000000000 * 253620144018584534991377614766080000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))))) = N3.frac (-2322075211768780922283139227682646161391897) (5072402880371690699827552295321600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1268100720092922674956888073830400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2220868838334393217079740288516659 : Int) * 5072402880371690699827552295321600 - (-7259407344161303953524205853354157 : Int) * 1268100720092922674956888073830400) * (5072402880371690699827552295321600 : Int) = (-1624068009176268914794755300712479 : Int) * 1268100720092922674956888073830400 * 5072402880371690699827552295321600 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))) = N3.frac (-1624068009176268914794755300712479) (5072402880371690699827552295321600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-35533901413305544974866873467182963 : Int) * 20289611521486762799310209181286400 - (-29037629376689094660926735867500209 : Int) * 20289611521486762799310209181286400) * (10144805760743381399655104590643200 : Int) = (-3248136018308225156970068799841377 : Int) * 20289611521486762799310209181286400 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))) = N3.frac (-3248136018308225156970068799841377) (10144805760743381399655104590643200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (317025180023230668739222018457600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-1624068009176268914794755300712479 : Int) * (317025180023230668739222018457600000000000000 : Int) = (-78988789268353100341621578013350213673876963 : Int) * 187500000000 * 5072402880371690699827552295321600 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)))) = N3.frac (-78988789268353100341621578013350213673876963) (317025180023230668739222018457600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-3248136018308225156970068799841377 : Int) * (634050360046461337478444036915200000000000000 : Int) = (-157977578534550992687224614496337291720103069 : Int) * 187500000000 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)))) = N3.frac (-157977578534550992687224614496337291720103069) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (317025180023230668739222018457600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (317025180023230668739222018457600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 317025180023230668739222018457600000000000000 + (-78988789268353100341621578013350213673876963 : Int) * 1) * (317025180023230668739222018457600000000000000 : Int) = (-78988789268353100341621578013350213673876963 : Int) * 1 * 317025180023230668739222018457600000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) = N3.frac (-78988789268353100341621578013350213673876963) (317025180023230668739222018457600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 634050360046461337478444036915200000000000000 + (-157977578534550992687224614496337291720103069 : Int) * 1) * (634050360046461337478444036915200000000000000 : Int) = (-157977578534550992687224614496337291720103069 : Int) * 1 * 634050360046461337478444036915200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) = N3.frac (-157977578534550992687224614496337291720103069) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-14879357048397768706204154601682827 : Int) * 20289611521486762799310209181286400 - (-35533901413305544974866873467182963 : Int) * 8115844608594705119724083672514560) * (40579223042973525598620418362572800 : Int) = (-3328982415377753581287026074048209 : Int) * 8115844608594705119724083672514560 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))) = N3.frac (-3328982415377753581287026074048209) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1268100720092922674956888073830400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-74396785240101576462393214670246973 : Int) * 1268100720092922674956888073830400 - (-2220868838334393217079740288516659 : Int) * 40579223042973525598620418362572800) * (8115844608594705119724083672514560 : Int) = (-665796482680198703168305087542777 : Int) * 40579223042973525598620418362572800 * 1268100720092922674956888073830400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))) = N3.frac (-665796482680198703168305087542777) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (4057922304297352559862041836257280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-3328982415377753581287026074048209 : Int) * (4057922304297352559862041836257280000000000000 : Int) = (-72358614840476697873937638596609971027404143 : Int) * 300000000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)))) = N3.frac (-72358614840476697873937638596609971027404143) (4057922304297352559862041836257280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (811584460859470511972408367251456000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-665796482680198703168305087542777 : Int) * (811584460859470511972408367251456000000000000 : Int) = (-14471722959501985668988921101566005096337479 : Int) * 300000000000 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)))) = N3.frac (-14471722959501985668988921101566005096337479) (811584460859470511972408367251456000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (317025180023230668739222018457600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (4057922304297352559862041836257280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-78988789268353100341621578013350213673876963 : Int) * 4057922304297352559862041836257280000000000000 + (-72358614840476697873937638596609971027404143 : Int) * 317025180023230668739222018457600000000000000) * (20289611521486762799310209181286400000000000000 : Int) = (-5417075587376981911233469185837463530265146347 : Int) * 317025180023230668739222018457600000000000000 * 4057922304297352559862041836257280000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) = N3.frac (-5417075587376981911233469185837463530265146347) (20289611521486762799310209181286400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (811584460859470511972408367251456000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-157977578534550992687224614496337291720103069 : Int) * 811584460859470511972408367251456000000000000 + (-14471722959501985668988921101566005096337479 : Int) * 634050360046461337478444036915200000000000000) * (20289611521486762799310209181286400000000000000 : Int) = (-5417075587093181407715910691421943462451735183 : Int) * 634050360046461337478444036915200000000000000 * 811584460859470511972408367251456000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) = N3.frac (-5417075587093181407715910691421943462451735183) (20289611521486762799310209181286400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-38120525499977840367673552596610779 : Int) * 40579223042973525598620418362572800 - (-74396785240101576462393214670246973 : Int) * 20289611521486762799310209181286400) * (8115844608594705119724083672514560 : Int) = (-368853151970820854590778104594917 : Int) * 20289611521486762799310209181286400 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))) = N3.frac (-368853151970820854590778104594917) (8115844608594705119724083672514560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-19060262749698008770913624621263599 : Int) * 8115844608594705119724083672514560 - (-14879357048397768706204154601682827 : Int) * 10144805760743381399655104590643200) * (40579223042973525598620418362572800 : Int) = (-1844265756803191552633725476640261 : Int) * 10144805760743381399655104590643200 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))) = N3.frac (-1844265756803191552633725476640261) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (8115844608594705119724083672514560 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (4057922304297352559862041836257280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-368853151970820854590778104594917 : Int) * (4057922304297352559862041836257280000000000000 : Int) = (-822239548858517001808444907612991494632113 : Int) * 500000000000 * 8115844608594705119724083672514560 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)))) = N3.frac (-822239548858517001808444907612991494632113) (4057922304297352559862041836257280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1844265756803191552633725476640261 : Int) * (20289611521486762799310209181286400000000000000 : Int) = (-4111197737491555695996767391830289476571729 : Int) * 500000000000 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)))) = N3.frac (-4111197737491555695996767391830289476571729) (20289611521486762799310209181286400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (4057922304297352559862041836257280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-5417075587376981911233469185837463530265146347 : Int) * 4057922304297352559862041836257280000000000000 + (-822239548858517001808444907612991494632113 : Int) * 20289611521486762799310209181286400000000000000) * (634050360046461337478444036915200000000000000 : Int) = (-169412087035039828007578481574235265241822091 : Int) * 20289611521486762799310209181286400000000000000 * 4057922304297352559862041836257280000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))))) = N3.frac (-169412087035039828007578481574235265241822091) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (20289611521486762799310209181286400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (48773104618958564421418772070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-5417075587093181407715910691421943462451735183 : Int) * 20289611521486762799310209181286400000000000000 + (-4111197737491555695996767391830289476571729 : Int) * 20289611521486762799310209181286400000000000000) * (48773104618958564421418772070400000000000000 : Int) = (-13031699001996810008201700622148494595981507 : Int) * 20289611521486762799310209181286400000000000000 * 20289611521486762799310209181286400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))))) = N3.frac (-13031699001996810008201700622148494595981507) (48773104618958564421418772070400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1560739347806674061485400706252800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-2980913151512327381808637199600667 : Int) * 10144805760743381399655104590643200 - (-19060262749698008770913624621263599 : Int) * 1560739347806674061485400706252800) * (20289611521486762799310209181286400 : Int) = (-631345470264238421685034352281473 : Int) * 1560739347806674061485400706252800 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo))) = N3.frac (-631345470264238421685034352281473) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (156073934780667406148540070625280 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-298091315150895208589864393390193 : Int) * 20289611521486762799310209181286400 - (-38120525499977840367673552596610779 : Int) * 156073934780667406148540070625280) * (20289611521486762799310209181286400 : Int) = (-631345469638536749008818544114311 : Int) * 156073934780667406148540070625280 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi))) = N3.frac (-631345469638536749008818544114311) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-631345470264238421685034352281473 : Int) * (1 : Int) = (0 : Int) * 1 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-631345469638536749008818544114311 : Int) * (1 : Int) = (0 : Int) * 1 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-169412087035039828007578481574235265241822091 : Int) * 1 + (0 : Int) * 634050360046461337478444036915200000000000000) * (634050360046461337478444036915200000000000000 : Int) = (-169412087035039828007578481574235265241822091 : Int) * 634050360046461337478444036915200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo))))) = N3.frac (-169412087035039828007578481574235265241822091) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (48773104618958564421418772070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (48773104618958564421418772070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-13031699001996810008201700622148494595981507 : Int) * 1 + (0 : Int) * 48773104618958564421418772070400000000000000) * (48773104618958564421418772070400000000000000 : Int) = (-13031699001996810008201700622148494595981507 : Int) * 48773104618958564421418772070400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi))))) = N3.frac (-13031699001996810008201700622148494595981507) (48773104618958564421418772070400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (126810072009292267495688807383040 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((207925615724550702689244332465223 : Int) * 40579223042973525598620418362572800 - (68713464511956980378299661111308149 : Int) * 126810072009292267495688807383040) * (40579223042973525598620418362572800 : Int) = (-2177267480100755517741474722436789 : Int) * 126810072009292267495688807383040 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) = N3.frac (-2177267480100755517741474722436789) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (624295739122669624594160282501120 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((33268098515993682566585473023519261 : Int) * 40579223042973525598620418362572800 - (68713464511869222684639836203140987 : Int) * 20289611521486762799310209181286400) * (624295739122669624594160282501120 : Int) = (-33496422767413193099521387016961 : Int) * 20289611521486762799310209181286400 * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) = N3.frac (-33496422767413193099521387016961) (624295739122669624594160282501120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((13854919977472082471988420203465901 : Int) * 20289611521486762799310209181286400 - (34025570261988100143824475800162901 : Int) * 10144805760743381399655104590643200) * (20289611521486762799310209181286400 : Int) = (-6315730307043935199847635393231099 : Int) * 10144805760743381399655104590643200 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo))) = N3.frac (-6315730307043935199847635393231099) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (507240288037169069982755229532160 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((27709839954988043790806752861015383 : Int) * 507240288037169069982755229532160 - (850639256548627223714340551026983 : Int) * 20289611521486762799310209181286400) * (20289611521486762799310209181286400 : Int) = (-6315730306957045157766869180063937 : Int) * 20289611521486762799310209181286400 * 507240288037169069982755229532160 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi))) = N3.frac (-6315730306957045157766869180063937) (20289611521486762799310209181286400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-2177267480100755517741474722436789 : Int) * 20289611521486762799310209181286400 + (-6315730307043935199847635393231099 : Int) * 40579223042973525598620418362572800) * (40579223042973525598620418362572800 : Int) = (-14808728094188625917436745508898987 : Int) * 40579223042973525598620418362572800 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) = N3.frac (-14808728094188625917436745508898987) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (624295739122669624594160282501120 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-33496422767413193099521387016961 : Int) * 20289611521486762799310209181286400 + (-6315730306957045157766869180063937 : Int) * 624295739122669624594160282501120) * (40579223042973525598620418362572800 : Int) = (-14808728093795947867002628516230339 : Int) * 624295739122669624594160282501120 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) = N3.frac (-14808728093795947867002628516230339) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (120935508736889140601815040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-17353031581173900000 : Int) * (157148464642155793327314923 : Int) * (120935508736889140601815040000000000000000 : Int) = (-27270022698683194635322758212112033281097 : Int) * 184532941798231720889 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-27270022698683194635322758212112033281097) (120935508736889140601815040000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (967484069895113124814520320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-17353031581173900000 : Int) * (1257187716482548928405104471 : Int) * (967484069895113124814520320000000000000000 : Int) = (-218160181475855707338878011055169463185069 : Int) * 184532941798231720889 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-218160181475855707338878011055169463185069) (967484069895113124814520320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (20289611521486762799310209181286400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (2536201440185845349913776147660800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-29037629376689094660926735867500209 : Int) * 20289611521486762799310209181286400 - (27709839954988043790806752861015383 : Int) * 20289611521486762799310209181286400) * (2536201440185845349913776147660800 : Int) = (-7093433666459642306466686091064449 : Int) * 20289611521486762799310209181286400 * 20289611521486762799310209181286400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo))) = N3.frac (-7093433666459642306466686091064449) (2536201440185845349913776147660800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (5072402880371690699827552295321600 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (10144805760743381399655104590643200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (2028961152148676279931020918128640 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-7259407344161303953524205853354157 : Int) * 10144805760743381399655104590643200 - (13854919977472082471988420203465901 : Int) * 5072402880371690699827552295321600) * (2028961152148676279931020918128640 : Int) = (-5674746933158938075807366382034843 : Int) * 5072402880371690699827552295321600 * 10144805760743381399655104590643200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi))) = N3.frac (-5674746933158938075807366382034843) (2028961152148676279931020918128640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (120935508736889140601815040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (2536201440185845349913776147660800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (15479745118321809997032325120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-27270022698683194635322758212112033281097 : Int) * 2536201440185845349913776147660800 + (-7093433666459642306466686091064449 : Int) * 120935508736889140601815040000000000000000) * (15479745118321809997032325120000000000000000 : Int) = (-46785446123568914162751770149932377613496041 : Int) * 120935508736889140601815040000000000000000 * 2536201440185845349913776147660800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) = N3.frac (-46785446123568914162751770149932377613496041) (15479745118321809997032325120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (967484069895113124814520320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (2028961152148676279931020918128640 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (61918980473287239988129300480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-218160181475855707338878011055169463185069 : Int) * 2028961152148676279931020918128640 + (-5674746933158938075807366382034843 : Int) * 967484069895113124814520320000000000000000) * (61918980473287239988129300480000000000000000 : Int) = (-187141784486736811040176668721777763368453791 : Int) * 967484069895113124814520320000000000000000 * 2028961152148676279931020918128640 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) = N3.frac (-187141784486736811040176668721777763368453791) (61918980473287239988129300480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (15479745118321809997032325120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (15479745118321809997032325120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-46785446123568914162751770149932377613496041 : Int) * 1 + (0 : Int) * 15479745118321809997032325120000000000000000) * (15479745118321809997032325120000000000000000 : Int) = (-46785446123568914162751770149932377613496041 : Int) * 15479745118321809997032325120000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat)) = N3.frac (-46785446123568914162751770149932377613496041) (15479745118321809997032325120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (61918980473287239988129300480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (61918980473287239988129300480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-187141784486736811040176668721777763368453791 : Int) * 1 + (0 : Int) * 61918980473287239988129300480000000000000000) * (61918980473287239988129300480000000000000000 : Int) = (-187141784486736811040176668721777763368453791 : Int) * 61918980473287239988129300480000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat)) = N3.frac (-187141784486736811040176668721777763368453791) (61918980473287239988129300480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (61918980473287239988129300480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (247675921893148959952517201920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-14808728094188625917436745508898987 : Int) * 61918980473287239988129300480000000000000000 - (-187141784486736811040176668721777763368453791 : Int) * 40579223042973525598620418362572800) * (247675921893148959952517201920000000000000000 : Int) = (658181834637690494176351538724397509772643289 : Int) * 40579223042973525598620418362572800 * 61918980473287239988129300480000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat))) = N3.frac (658181834637690494176351538724397509772643289) (247675921893148959952517201920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (15479745118321809997032325120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (247675921893148959952517201920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-14808728093795947867002628516230339 : Int) * 15479745118321809997032325120000000000000000 - (-46785446123568914162751770149932377613496041 : Int) * 40579223042973525598620418362572800) * (247675921893148959952517201920000000000000000 : Int) = (658181834670242593236092357334035601630389781 : Int) * 40579223042973525598620418362572800 * 15479745118321809997032325120000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat))) = N3.frac (658181834670242593236092357334035601630389781) (247675921893148959952517201920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (1268100720092922674956888073830400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-580518830711325560985319295895394923941189 : Int) * (634050360046461337478444036915200000000000000 : Int) = (-580518830711325560985319295895394923941189 : Int) * 1 * 1268100720092922674956888073830400000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo)))))) = N3.frac (-580518830711325560985319295895394923941189) (634050360046461337478444036915200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (5072402880371690699827552295321600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (2536201440185845349913776147660800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2322075211768780922283139227682646161391897 : Int) * (2536201440185845349913776147660800000000000000 : Int) = (-2322075211768780922283139227682646161391897 : Int) * 1 * 5072402880371690699827552295321600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2322075211768780922283139227682646161391897) (2536201440185845349913776147660800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (247675921893148959952517201920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (2536201440185845349913776147660800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((658181834637690494176351538724397509772643289 : Int) * 2536201440185845349913776147660800000000000000 - (-2322075211768780922283139227682646161391897 : Int) * 247675921893148959952517201920000000000000000) * (63405036004646133747844403691520000000000000000 : Int) = (168552601547542986032203072394137828655831479409 : Int) * 247675921893148959952517201920000000000000000 * 2536201440185845349913776147660800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))))))) = N3.frac (168552601547542986032203072394137828655831479409) (63405036004646133747844403691520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (247675921893148959952517201920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (15851259001161533436961100922880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((658181834670242593236092357334035601630389781 : Int) * 634050360046461337478444036915200000000000000 - (-580518830711325560985319295895394923941189 : Int) * 247675921893148959952517201920000000000000000) * (15851259001161533436961100922880000000000000000 : Int) = (42138150389663309106134543851775663377443475709 : Int) * 247675921893148959952517201920000000000000000 * 634050360046461337478444036915200000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))))))) = N3.frac (42138150389663309106134543851775663377443475709) (15851259001161533436961100922880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (48773104618958564421418772070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((168552601547542986032203072394137828655831479409 : Int) * 48773104618958564421418772070400000000000000 - (-13031699001996810008201700622148494595981507 : Int) * 63405036004646133747844403691520000000000000000) * (63405036004646133747844403691520000000000000000 : Int) = (185493810250138839042865283202930871630607438509 : Int) * 63405036004646133747844403691520000000000000000 * 48773104618958564421418772070400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)))))) = N3.frac (185493810250138839042865283202930871630607438509) (63405036004646133747844403691520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (15851259001161533436961100922880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (634050360046461337478444036915200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (990703687572595839810068807680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((42138150389663309106134543851775663377443475709 : Int) * 634050360046461337478444036915200000000000000 - (-169412087035039828007578481574235265241822091 : Int) * 15851259001161533436961100922880000000000000000) * (990703687572595839810068807680000000000000000 : Int) = (2898340785346206550395250368195721563030564249 : Int) * 15851259001161533436961100922880000000000000000 * 634050360046461337478444036915200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)))))) = N3.frac (2898340785346206550395250368195721563030564249) (990703687572595839810068807680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (2811284379 : Int) * (137438953472 : Int) = (2811284379 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G038082FS48.d.lo) = N3.frac (2811284379) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (2811284561 : Int) * (137438953472 : Int) = (2811284561 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G038082FS48.d.hi) = N3.frac (2811284561) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((185493810250138839042865283202930871630607438509 : Int) * 137438953472 - (2811284561 : Int) * 63405036004646133747844403691520000000000000000) * (63405036004646133747844403691520000000000000000 : Int) = (184196873724455638007776015966108371630607438509 : Int) * 63405036004646133747844403691520000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G038082FS48.d.hi)) = N3.frac (184196873724455638007776015966108371630607438509) (63405036004646133747844403691520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (990703687572595839810068807680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (990703687572595839810068807680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((2898340785346206550395250368195721563030564249 : Int) * 137438953472 - (2811284379 : Int) * 990703687572595839810068807680000000000000000) * (990703687572595839810068807680000000000000000 : Int) = (2878076153444320417318784208315604375530564249 : Int) * 990703687572595839810068807680000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G038082FS48.d.lo)) = N3.frac (2878076153444320417318784208315604375530564249) (990703687572595839810068807680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G038082D.lo = N3.frac (184196873724455638007776015966108371630607438509) (63405036004646133747844403691520000000000000000) := by simp only [q11EdgeS005G038082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G038082D.hi = N3.frac (2878076153444320417318784208315604375530564249) (990703687572595839810068807680000000000000000) := by simp only [q11EdgeS005G038082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (63405036004646133747844403691520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (184196873724455638007776015966108371630607438509 : Int) * 63405036004646133747844403691520000000000000000 = (184196873724455638007776015966108371630607438509 : Int) * 63405036004646133747844403691520000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.lo)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G038082FS48.d.hi)) = q11EdgeS005G038082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (990703687572595839810068807680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (990703687572595839810068807680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (2878076153444320417318784208315604375530564249 : Int) * 990703687572595839810068807680000000000000000 = (2878076153444320417318784208315604375530564249 : Int) * 990703687572595839810068807680000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E2.l.hi) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E2.a.hi)))) - (((q11EdgeS005G038082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * q11EdgeS005G038082E0.l.lo) + (q11EdgeS005G038082Yp * q11EdgeS005G038082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 0 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 5 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 6 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 7 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082PE.getD 8 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 0 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 1 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 2 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 4 dflt).l.hi) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G038082Xp * (q11EdgeS005G038082FE.getD 3 dflt).l.lo) + (q11EdgeS005G038082Yp * (q11EdgeS005G038082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G038082FS48.d.lo)) = q11EdgeS005G038082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G038082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G038082C q11LiteralS005G038082S = q11EdgeS005G038082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G038082C q11LiteralS005G038082S q11EdgeS005G038082X q11EdgeS005G038082Y q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 q11EdgeS005G038082W
    q11EdgeS005G038082X_exact q11EdgeS005G038082Y_exact q11EdgeS005G038082PE_exact q11EdgeS005G038082FE_exact q11EdgeS005G038082E0_exact q11EdgeS005G038082E2_exact q11LiteralS005G038082FS48_exact q11EdgeS005G038082WCore_exact
theorem q11EdgeS005G038082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G038082C q11LiteralS005G038082S = (q11EdgeS005G038082W, q11EdgeS005G038082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G038082C q11LiteralS005G038082S q11EdgeS005G038082X q11EdgeS005G038082Y q11EdgeS005G038082Xp q11EdgeS005G038082Yp q11EdgeS005G038082PE q11EdgeS005G038082FE q11EdgeS005G038082E0 q11EdgeS005G038082E2 q11LiteralS005G038082FS48 q11EdgeS005G038082W q11EdgeS005G038082D
    q11EdgeS005G038082X_exact q11EdgeS005G038082Y_exact q11EdgeS005G038082Xp_exact q11EdgeS005G038082Yp_exact q11EdgeS005G038082PE_exact q11EdgeS005G038082FE_exact q11EdgeS005G038082E0_exact q11EdgeS005G038082E2_exact q11LiteralS005G038082FS48_exact q11EdgeS005G038082WCore_exact q11EdgeS005G038082DCore_exact
def q11EdgeS005G038082TAtanMagnitude : Rat := ((13575085333 : Rat) / 500000000)
def q11EdgeS005G038082TAtanReduced : Rat := ((500000000 : Rat) / 13575085333)
def q11EdgeS005G038082TAtanRatio : Rat := ((500000000 : Rat) / 13575085333)
def q11EdgeS005G038082TAtanDown : Rat := ((40497411279 : Rat) / 1099511627776)
def q11EdgeS005G038082TAtanUp : Rat := ((2531088205 : Rat) / 68719476736)
def q11EdgeS005G038082TAtanIndex : Nat := 0
theorem q11EdgeS005G038082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G038082T = q11EdgeS005G038082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G038082T = N3.frac (13575085333) (500000000) := by simp only [q11LiteralS005G038082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (13575085333 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G038082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082TAtanMagnitude = N3.frac (13575085333) (500000000) := by simp only [q11EdgeS005G038082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13575085333 : Int) * 500000000 = (13575085333 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G038082T = q11EdgeS005G038082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G038082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082TAtanMagnitude = q11EdgeS005G038082TAtanReduced := by
  have hBridge1 : q11EdgeS005G038082TAtanMagnitude = N3.frac (13575085333) (500000000) := by simp only [q11EdgeS005G038082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G038082TAtanReduced = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (13575085333 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G038082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (13575085333 : Int) = (500000000 : Int) * 1 * (13575085333 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G038082TAtanMagnitude) = N3.frac (500000000) (13575085333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G038082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G038082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G038082TAtanMagnitude) = N3.frac (500000000) (13575085333) := hBridge14.trans hBridge13
  have hInt16 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 13575085333 = (500000000 : Int) * 13575085333 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G038082TAtanMagnitude) = q11EdgeS005G038082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G038082TAtanIndex_exact : atIdx q11EdgeS005G038082TAtanReduced = q11EdgeS005G038082TAtanIndex := by
  have hBridge1 : q11EdgeS005G038082TAtanReduced = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt26 : 0 < (13575085333 : Int) := by decide +kernel
  have hInt27 : 0 < (8 : Int) := by decide +kernel
  have hInt28 : (500000000 : Int) * 8 < (1 : Int) * 13575085333 := by decide +kernel
  have hBridge29 : q11EdgeS005G038082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS005G038082TAtanIndex]
theorem q11EdgeS005G038082TAtanRatio_exact : (q11EdgeS005G038082TAtanReduced - (q11EdgeS005G038082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082TAtanReduced * ((q11EdgeS005G038082TAtanIndex : Rat) / 4)) = q11EdgeS005G038082TAtanRatio := by
  have hBridge1 : q11EdgeS005G038082TAtanReduced = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G038082TAtanRatio = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS005G038082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G038082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 1 - (0 : Int) * 13575085333) * (13575085333 : Int) = (500000000 : Int) * 13575085333 * 1 := by decide +kernel
  have hBridge18 : (q11EdgeS005G038082TAtanReduced - ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (13575085333) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13575085333 * 1 := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082TAtanReduced * ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G038082TAtanReduced * ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (500000000 : Int) * 1 * (13575085333 : Int) = (500000000 : Int) * 13575085333 * (1 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G038082TAtanReduced - ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082TAtanReduced * ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (500000000) (13575085333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13575085333 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (500000000 : Int) * 13575085333 = (500000000 : Int) * 13575085333 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082TAtanReduced - ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082TAtanReduced * ((q11EdgeS005G038082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082TAtanDown_exact : rdn q11EdgeS005G038082TAtanRatio = q11EdgeS005G038082TAtanDown := by
  have hBridge1 : q11EdgeS005G038082TAtanRatio = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (13575085333 : Nat) := by decide +kernel
  have hInt3 : (40497411279 : Int) * 13575085333 ≤ (500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (500000000 : Int) * 1099511627776 < ((40497411279 : Int)+1) * 13575085333 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G038082TAtanRatio * (1099511627776 : Rat)⌋ = (40497411279 : Int) := N3.floor_mul (40497411279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G038082TAtanRatio) = N3.frac (40497411279) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40497411279 : Int) * 1099511627776 = (40497411279 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G038082TAtanRatio) = q11EdgeS005G038082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G038082TAtanUp_exact : rup q11EdgeS005G038082TAtanRatio = q11EdgeS005G038082TAtanUp := by
  have hBridge1 : q11EdgeS005G038082TAtanRatio = N3.frac (500000000) (13575085333) := by simp only [q11EdgeS005G038082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G038082TAtanRatio) = N3.frac (-500000000) (13575085333) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (500000000) (13575085333))
  have hInt3 : 0 < (13575085333 : Nat) := by decide +kernel
  have hInt4 : (-40497411280 : Int) * 13575085333 ≤ (-500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-500000000 : Int) * 1099511627776 < ((-40497411280 : Int)+1) * 13575085333 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G038082TAtanRatio) * (1099511627776 : Rat)⌋ = (-40497411280 : Int) := N3.floor_mul (-40497411280 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G038082TAtanRatio) = N3.frac (40497411280) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082TAtanUp = N3.frac (2531088205) (68719476736) := by simp only [q11EdgeS005G038082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40497411280 : Int) * 68719476736 = (2531088205 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G038082TAtanRatio) = q11EdgeS005G038082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G038082TAtanH0 : Rat := ((993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G038082TAtanH1 : Rat := ((821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G038082TAtanH2 : Rat := ((135915532244737679989269746281813185595349613898334988406075270803422084477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G038082TAtanH3 : Rat := ((16059573849231435077572569285180827293282919920455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G038082TAtanH4 : Rat := ((13283423652878216634025367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082TAtanP1 : Rat := ((1640040320300476415841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082TAtanP2 : Rat := ((2689732252211289274466939494716653555737281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082TAtanP3 : Rat := ((4411269344439124676025716126165210102101575783451566517102668321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082TAtanP4 : Rat := ((7234659588585614656115457690848699030653338311702365008340113893102516124911493272961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082TAtanP5 : Rat := ((11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082TAtanP6 : Rat := ((19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082TAtanH6_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 6 0 = q11EdgeS005G038082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G038082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G038082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G038082TAtanH5_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 5 1 = q11EdgeS005G038082TAtanH5 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-1640040320300476415841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH6)) = q11EdgeS005G038082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 5 0 q11EdgeS005G038082TAtanH6 q11EdgeS005G038082TAtanH5
    q11EdgeS005G038082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a71daaf36e4d1dde : q11EdgeS005G038082TAtanH4 = N3.frac (13283423652878216634025367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanH4_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 4 2 = q11EdgeS005G038082TAtanH4 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1640040320300476415841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1640040320300476415841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH5) = N3.frac (-1640040320300476415841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1640040320300476415841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283423652878216634025367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH5)) = N3.frac (13283423652878216634025367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH4 = N3.frac (13283423652878216634025367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a71daaf36e4d1dde
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13283423652878216634025367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283423652878216634025367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH5)) = q11EdgeS005G038082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 4 1 q11EdgeS005G038082TAtanH5 q11EdgeS005G038082TAtanH4
    q11EdgeS005G038082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c75343938baf8df3 : q11EdgeS005G038082TAtanH3 = N3.frac (16059573849231435077572569285180827293282919920455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanH3_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 3 3 = q11EdgeS005G038082TAtanH3 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH4 = N3.frac (13283423652878216634025367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a71daaf36e4d1dde
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1640040320300476415841 : Int) * (13283423652878216634025367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2420594486928146095423410671183703276048293183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH4) = N3.frac (-2420594486928146095423410671183703276048293183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2420594486928146095423410671183703276048293183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059573849231435077572569285180827293282919920455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH4)) = N3.frac (16059573849231435077572569285180827293282919920455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH3 = N3.frac (16059573849231435077572569285180827293282919920455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c75343938baf8df3
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16059573849231435077572569285180827293282919920455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059573849231435077572569285180827293282919920455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH4)) = q11EdgeS005G038082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 3 2 q11EdgeS005G038082TAtanH4 q11EdgeS005G038082TAtanH3
    q11EdgeS005G038082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e9c45263ff5f84fc : q11EdgeS005G038082TAtanH2 = N3.frac (135915532244737679989269746281813185595349613898334988406075270803422084477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanH2_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 2 4 = q11EdgeS005G038082TAtanH2 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH3 = N3.frac (16059573849231435077572569285180827293282919920455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c75343938baf8df3
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-1640040320300476415841 : Int) * (16059573849231435077572569285180827293282919920455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-26338348639582677728832255078308024673329232217534273857681339221927655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH3) = N3.frac (-26338348639582677728832255078308024673329232217534273857681339221927655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-26338348639582677728832255078308024673329232217534273857681339221927655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135915532244737679989269746281813185595349613898334988406075270803422084477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH3)) = N3.frac (135915532244737679989269746281813185595349613898334988406075270803422084477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH2 = N3.frac (135915532244737679989269746281813185595349613898334988406075270803422084477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9c45263ff5f84fc
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135915532244737679989269746281813185595349613898334988406075270803422084477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135915532244737679989269746281813185595349613898334988406075270803422084477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH3)) = q11EdgeS005G038082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 2 3 q11EdgeS005G038082TAtanH3 q11EdgeS005G038082TAtanH2
    q11EdgeS005G038082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d340d97c34d9874d : q11EdgeS005G038082TAtanH1 = N3.frac (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanH1_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 1 5 = q11EdgeS005G038082TAtanH1 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH2 = N3.frac (135915532244737679989269746281813185595349613898334988406075270803422084477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9c45263ff5f84fc
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1640040320300476415841 : Int) * (135915532244737679989269746281813185595349613898334988406075270803422084477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-222906953036469314991680194574761107785711233620126943594190874146354799361401853061154083000157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH2) = N3.frac (-222906953036469314991680194574761107785711233620126943594190874146354799361401853061154083000157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-222906953036469314991680194574761107785711233620126943594190874146354799361401853061154083000157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH2)) = N3.frac (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH1 = N3.frac (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d340d97c34d9874d
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH2)) = q11EdgeS005G038082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 1 4 q11EdgeS005G038082TAtanH2 q11EdgeS005G038082TAtanH1
    q11EdgeS005G038082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_470541fda927749c : q11EdgeS005G038082TAtanH0 = N3.frac (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanH0_exact : hsum (-q11EdgeS005G038082TAtanDown ^ 2) 0 6 = q11EdgeS005G038082TAtanH0 := by
  have hBridge1 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (-1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082TAtanH1 = N3.frac (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d340d97c34d9874d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1640040320300476415841 : Int) * (821686287970440973777108316291553280798684107406450935598828446389115530027462406199656941221581289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-449199547636517171976524743226085210276881285895621136315486885390688321664281635449459423295501981219870144639049599683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH1) = N3.frac (-449199547636517171976524743226085210276881285895621136315486885390688321664281635449459423295501981219870144639049599683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-449199547636517171976524743226085210276881285895621136315486885390688321664281635449459423295501981219870144639049599683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH1)) = N3.frac (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082TAtanH0 = N3.frac (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_470541fda927749c
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G038082TAtanDown ^ 2)) * q11EdgeS005G038082TAtanH1)) = q11EdgeS005G038082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G038082TAtanDown ^ 2) 0 5 q11EdgeS005G038082TAtanH1 q11EdgeS005G038082TAtanH0
    q11EdgeS005G038082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G038082TAtanP0_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G038082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_ba3d32dc57b05bde : q11EdgeS005G038082TAtanP1 = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP1_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082TAtanP1 := by
  have hBridge1 : q11EdgeS005G038082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP0 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP1 = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba3d32dc57b05bde
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1640040320300476415841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1640040320300476415841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP0 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 0 q11EdgeS005G038082TAtanP0 q11EdgeS005G038082TAtanP1 q11EdgeS005G038082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_5237b7441997ca51 : q11EdgeS005G038082TAtanP2 = N3.frac (2689732252211289274466939494716653555737281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP2_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082TAtanP2 := by
  have hBridge1 : q11EdgeS005G038082TAtanP1 = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba3d32dc57b05bde
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1640040320300476415841 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2689732252211289274466939494716653555737281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP1 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (2689732252211289274466939494716653555737281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP2 = N3.frac (2689732252211289274466939494716653555737281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5237b7441997ca51
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2689732252211289274466939494716653555737281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2689732252211289274466939494716653555737281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP1 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 1 q11EdgeS005G038082TAtanP1 q11EdgeS005G038082TAtanP2 q11EdgeS005G038082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_6839fe2cb064e3ff : q11EdgeS005G038082TAtanP3 = N3.frac (4411269344439124676025716126165210102101575783451566517102668321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP3_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082TAtanP3 := by
  have hBridge1 : q11EdgeS005G038082TAtanP2 = N3.frac (2689732252211289274466939494716653555737281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5237b7441997ca51
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2689732252211289274466939494716653555737281 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4411269344439124676025716126165210102101575783451566517102668321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP2 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (4411269344439124676025716126165210102101575783451566517102668321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP3 = N3.frac (4411269344439124676025716126165210102101575783451566517102668321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6839fe2cb064e3ff
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4411269344439124676025716126165210102101575783451566517102668321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4411269344439124676025716126165210102101575783451566517102668321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP2 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 2 q11EdgeS005G038082TAtanP2 q11EdgeS005G038082TAtanP3 q11EdgeS005G038082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_35661230e9e0f07f : q11EdgeS005G038082TAtanP4 = N3.frac (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP4_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082TAtanP4 := by
  have hBridge1 : q11EdgeS005G038082TAtanP3 = N3.frac (4411269344439124676025716126165210102101575783451566517102668321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6839fe2cb064e3ff
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4411269344439124676025716126165210102101575783451566517102668321 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP3 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP4 = N3.frac (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35661230e9e0f07f
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP3 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 3 q11EdgeS005G038082TAtanP3 q11EdgeS005G038082TAtanP4 q11EdgeS005G038082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_36866aac006a4c58 : q11EdgeS005G038082TAtanP5 = N3.frac (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP5_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082TAtanP5 := by
  have hBridge1 : q11EdgeS005G038082TAtanP4 = N3.frac (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35661230e9e0f07f
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7234659588585614656115457690848699030653338311702365008340113893102516124911493272961 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP4 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP5 = N3.frac (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36866aac006a4c58
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP4 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 4 q11EdgeS005G038082TAtanP4 q11EdgeS005G038082TAtanP5 q11EdgeS005G038082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_06336b29e15353cf : q11EdgeS005G038082TAtanP6 = N3.frac (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanP6_exact : (q11EdgeS005G038082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082TAtanP6 := by
  have hBridge1 : q11EdgeS005G038082TAtanP5 = N3.frac (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36866aac006a4c58
  have hBridge2 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (40497411279 : Int) * (40497411279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1640040320300476415841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G038082TAtanDown ^ 2) = (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanDown) := pow_two q11EdgeS005G038082TAtanDown
  have hBridge9 : (q11EdgeS005G038082TAtanDown ^ 2) = N3.frac (1640040320300476415841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (11865133428928864391020214314687493908639886083941052541496859762949467833610178455857119539526503557375201 : Int) * (1640040320300476415841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G038082TAtanP5 * (q11EdgeS005G038082TAtanDown ^ 2)) = N3.frac (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G038082TAtanP6 = N3.frac (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06336b29e15353cf
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082TAtanP5 * (q11EdgeS005G038082TAtanDown ^ 2)) = q11EdgeS005G038082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082TAtanDown ^ 2) 5 q11EdgeS005G038082TAtanP5 q11EdgeS005G038082TAtanP6 q11EdgeS005G038082TAtanP5_exact hBridge19
def q11EdgeS005G038082TAtanSeries : QI := ⟨((48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Rat) / (385 * 2 ^ 520)), ((48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G038082TAtanShifted : QI := ⟨((48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Rat) / (385 * 2 ^ 520)), ((48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G038082TAtanPositive : QI := ⟨((38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Rat) / (7343292236328125 * 2 ^ 520)), ((38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G038082TAtanValue : QI := ⟨((1686629713065 : Rat) / 1099511627776), ((1686629713067 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a6a16778b17c3b6b : q11EdgeS005G038082TAtanSeries.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_2250b6dcc150a905 : q11EdgeS005G038082TAtanSeries.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G038082TAtanSeries_exact : atser q11EdgeS005G038082TAtanRatio = q11EdgeS005G038082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G038082TAtanRatio q11EdgeS005G038082TAtanDown q11EdgeS005G038082TAtanUp q11EdgeS005G038082TAtanH0 q11EdgeS005G038082TAtanP6 q11EdgeS005G038082TAtanSeries
    q11EdgeS005G038082TAtanDown_exact q11EdgeS005G038082TAtanUp_exact q11EdgeS005G038082TAtanH0_exact q11EdgeS005G038082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G038082TAtanSeries.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a16778b17c3b6b
      have hBridge3 : q11EdgeS005G038082TAtanSeries.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2250b6dcc150a905
      have hBridge4 : q11EdgeS005G038082TAtanDown = N3.frac (40497411279) (1099511627776) := by simp only [q11EdgeS005G038082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G038082TAtanUp = N3.frac (2531088205) (68719476736) := by simp only [q11EdgeS005G038082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G038082TAtanH0 = N3.frac (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_470541fda927749c
      have hBridge7 : q11EdgeS005G038082TAtanP6 = N3.frac (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06336b29e15353cf
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (40497411279 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (40497411279 : Int) * (993717003515823289845552356477933486406659848953355431303488365382758646154819578296964001589557563121602851064868735350077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (40242966186315784753162158169214492287016859747720052588565799400297003148924960370333493569429922385380553749272972283620674313318483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) = N3.frac (40242966186315784753162158169214492287016859747720052588565799400297003148924960370333493569429922385380553749272972283620674313318483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (40497411279 : Int) * (19459297229188384779285177087092745352580789791524863544970463900212809712391408811442521581875642655557975127250956698136959041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (788051163090747141776415456124342110960680108262027067535022788474340570546880585263212357770051572854567053956734354050672283353754423439 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) = N3.frac (788051163090747141776415456124342110960680108262027067535022788474340570546880585263212357770051572854567053956734354050672283353754423439) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (788051163090747141776415456124342110960680108262027067535022788474340570546880585263212357770051572854567053956734354050672283353754423439 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (60619320237749780136647342778795546996975392943232851348847906805718505426683121943324027520773197911889773381287258003897867950288801803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (60619320237749780136647342778795546996975392943232851348847906805718505426683121943324027520773197911889773381287258003897867950288801803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt34 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt35 : ((40242966186315784753162158169214492287016859747720052588565799400297003148924960370333493569429922385380553749272972283620674313318483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (60619320237749780136647342778795546996975392943232851348847906805718505426683121943324027520773197911889773381287258003897867950288801803 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) - ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt39 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt40 : ((40242966186315784753162158169214492287016859747720052588565799400297003148924960370333493569429922385380553749272972283620674313318483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (60619320237749780136647342778795546996975392943232851348847906805718505426683121943324027520773197911889773381287258003897867950288801803 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (48650760880515617793506530971644422804810963037658640288281947613491126131203415162852870481923346302626020165007334165614734711009663257989325869966223745163 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) + ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (48650760880515617793506530971644422804810963037658640288281947613491126131203415162852870481923346302626020165007334165614734711009663257989325869966223745163) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((2531088205 : Int) * 1099511627776 - (40497411279 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G038082TAtanUp - q11EdgeS005G038082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt50 : ((48650760880515617793506530971644422804810963037658640288281947613491126131203415162852870481923346302626020165007334165614734711009663257989325869966223745163 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) + ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G038082TAtanUp - q11EdgeS005G038082TAtanDown)) = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt54 : (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) - ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G038082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt58 : (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanH0) + ((q11EdgeS005G038082TAtanDown * q11EdgeS005G038082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G038082TAtanUp - q11EdgeS005G038082TAtanDown)) = q11EdgeS005G038082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_78923ce47faa49b6 : q11EdgeS005G038082TAtanShifted.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_b4002f332d84192f : q11EdgeS005G038082TAtanShifted.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G038082TAtanShifted_exact : atanS q11EdgeS005G038082TAtanReduced = q11EdgeS005G038082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G038082TAtanReduced q11EdgeS005G038082TAtanRatio q11EdgeS005G038082TAtanIndex q11EdgeS005G038082TAtanSeries q11EdgeS005G038082TAtanShifted
    q11EdgeS005G038082TAtanIndex_exact q11EdgeS005G038082TAtanRatio_exact q11EdgeS005G038082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G038082TAtanShifted.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78923ce47faa49b6
      have hBridge3 : q11EdgeS005G038082TAtanShifted.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4002f332d84192f
      have hBridge4 : q11EdgeS005G038082TAtanSeries.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a16778b17c3b6b
      have hBridge5 : q11EdgeS005G038082TAtanSeries.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2250b6dcc150a905
      have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS005G038082TAtanSeries.lo) = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS005G038082TAtanSeries.hi) = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt17 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt18 : (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS005G038082TAtanSeries.lo) = q11EdgeS005G038082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt21 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt22 : (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS005G038082TAtanSeries.hi) = q11EdgeS005G038082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS005G038082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_a7e3c646b42f3fec : q11EdgeS005G038082TAtanPositive.lo = N3.frac (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_723ef6283c703330 : q11EdgeS005G038082TAtanPositive.hi = N3.frac (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082TAtanPositive_exact : atanP q11EdgeS005G038082TAtanMagnitude = q11EdgeS005G038082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082TAtanMagnitude q11EdgeS005G038082TAtanReduced q11EdgeS005G038082TAtanShifted q11EdgeS005G038082TAtanPositive q11EdgeS005G038082TAtanReduced_exact q11EdgeS005G038082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G038082TAtanMagnitude = N3.frac (13575085333) (500000000) := by simp only [q11EdgeS005G038082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082TAtanShifted.lo = N3.frac (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78923ce47faa49b6
  have hBridge3 : q11EdgeS005G038082TAtanShifted.hi = N3.frac (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4002f332d84192f
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (13575085333 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (48650760881717490985378187980726337738281332065371850573207961506571901560659183282298480245669664152305464573903867534096476260824410728625851859809145462923 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082TAtanShifted.hi) = N3.frac (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (48650760880515617746829654388577092099592509097986069100610895047201830592590526922449621303377342406266518974011971773459609207418474594987967548243846356853 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082TAtanShifted.lo) = N3.frac (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082TAtanPositive.lo = N3.frac (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e3c646b42f3fec
  have hBridge46 : q11EdgeS005G038082TAtanPositive.hi = N3.frac (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723ef6283c703330
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082TAtanShifted.hi) = q11EdgeS005G038082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082TAtanShifted.lo) = q11EdgeS005G038082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082TAtanValue_exact : atanI q11LiteralS005G038082T = q11EdgeS005G038082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G038082T q11EdgeS005G038082TAtanMagnitude q11EdgeS005G038082TAtanPositive q11EdgeS005G038082TAtanValue q11EdgeS005G038082TAtanMagnitude_exact q11EdgeS005G038082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G038082T = N3.frac (13575085333) (500000000) := by simp only [q11LiteralS005G038082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082TAtanPositive.lo = N3.frac (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e3c646b42f3fec
  have hBridge3 : q11EdgeS005G038082TAtanPositive.hi = N3.frac (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723ef6283c703330
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (13575085333 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G038082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt10 : (1686629713065 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10932670919623278138325239951138598970449321773291662971622716889684230532787880680553916689381434632336715570107357832664252903803813422153140665731224339146262809826820096 rfl
  have hInt11 : (38664150938940617788452426800455745307132273221034894716078939342248011787621042097829882909238476237909235023405367787964929658251148511036729043237541299402611468703204321 : Int) * 1099511627776 < ((1686629713065 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14272436761177014260776320714433914501618821981239935907398626644655999699528113392047263021528027377725111897674854714106719971599504104357488996706970860853737190173179903 rfl
  have hBridge12 : (rdn q11EdgeS005G038082TAtanPositive.lo) = N3.frac (1686629713065) 1099511627776 := root129_rdn_cert (1686629713065 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt14 : ((1686629713067 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10932672037074873809583875772806096172099683140145566530309036363118460160614026378096834727789094181319616284653979481249381343504874087829636942643617806716909856564969471 rfl
  have hInt15 : (38664150938963541701362047111048872700651844572782438479129379137470446831425417316017500101627250455442478379233243798283733726876030950831243016950749047352967046214614047 : Int) * 1099511627776 ≤ (1686629713067 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14272435643725418589517684892766417299968460614386032348712307171221770071701967694504344983120367828742211183128233065521591531898443438680992719794577393283090143435030528 rfl
  have hBridge16 : (rup q11EdgeS005G038082TAtanPositive.hi) = N3.frac (1686629713067) 1099511627776 := root129_rup_cert (1686629713067 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G038082TAtanValue.lo = N3.frac (1686629713065) (1099511627776) := by simp only [q11EdgeS005G038082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G038082TAtanValue.hi = N3.frac (1686629713067) (1099511627776) := by simp only [q11EdgeS005G038082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1686629713065 : Int) * 1099511627776 = (1686629713065 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G038082TAtanPositive.lo) = q11EdgeS005G038082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1686629713067 : Int) * 1099511627776 = (1686629713067 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G038082TAtanPositive.hi) = q11EdgeS005G038082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G038082T : QI := ⟨((1686629713065 : Rat) / 549755813888), ((1686629713067 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082T_exact : smul 2 (atanI q11LiteralS005G038082T) = q11EdgeS005G038082T := by
  exact q11TFromAtan082_exact q11LiteralS005G038082T q11EdgeS005G038082TAtanValue q11EdgeS005G038082T q11EdgeS005G038082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G038082TAtanValue.lo = N3.frac (1686629713065) (1099511627776) := by simp only [q11EdgeS005G038082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G038082TAtanValue.hi = N3.frac (1686629713067) (1099511627776) := by simp only [q11EdgeS005G038082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G038082T.lo = N3.frac (1686629713065) (549755813888) := by simp only [q11EdgeS005G038082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G038082T.hi = N3.frac (1686629713067) (549755813888) := by simp only [q11EdgeS005G038082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1686629713065 : Int) * (549755813888 : Int) = (1686629713065 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G038082TAtanValue.lo) = N3.frac (1686629713065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1686629713065 : Int) * 549755813888 = (1686629713065 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G038082TAtanValue.lo) = q11EdgeS005G038082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1686629713067 : Int) * (549755813888 : Int) = (1686629713067 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G038082TAtanValue.hi) = N3.frac (1686629713067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1686629713067 : Int) * 549755813888 = (1686629713067 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G038082TAtanValue.hi) = q11EdgeS005G038082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
