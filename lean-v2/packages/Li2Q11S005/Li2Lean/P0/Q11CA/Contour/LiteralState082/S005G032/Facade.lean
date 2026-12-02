/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.Edges08_08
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

def q11EdgeS005G032082PE : List EV := [q11EdgeS005G032082P00, q11EdgeS005G032082P01, q11EdgeS005G032082P02, q11EdgeS005G032082P03, q11EdgeS005G032082P04, q11EdgeS005G032082P05, q11EdgeS005G032082P06, q11EdgeS005G032082P07, q11EdgeS005G032082P08]
def q11EdgeS005G032082FE : List EV := [q11EdgeS005G032082F00, q11EdgeS005G032082F01, q11EdgeS005G032082F02, q11EdgeS005G032082F03, q11EdgeS005G032082F04]
theorem q11EdgeS005G032082PE_exact : q11PEdges q11EdgeS005G032082X q11EdgeS005G032082Y = q11EdgeS005G032082PE := by
  change [edge (q11EdgeS005G032082X - pinnedEdge 0) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 1) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 2) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 3) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 4) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 5) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 6) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 7) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X - pinnedEdge 8) q11EdgeS005G032082Y] = q11EdgeS005G032082PE
  rw [q11EdgeS005G032082P00_exact, q11EdgeS005G032082P01_exact, q11EdgeS005G032082P02_exact, q11EdgeS005G032082P03_exact, q11EdgeS005G032082P04_exact, q11EdgeS005G032082P05_exact, q11EdgeS005G032082P06_exact, q11EdgeS005G032082P07_exact, q11EdgeS005G032082P08_exact]
  rfl
theorem q11EdgeS005G032082FE_exact : q11FEdges q11EdgeS005G032082X q11EdgeS005G032082Y = q11EdgeS005G032082FE := by
  change [edge (q11EdgeS005G032082X + frequencyEdge 0) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X + frequencyEdge 1) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X + frequencyEdge 2) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X + frequencyEdge 3) q11EdgeS005G032082Y, edge (q11EdgeS005G032082X + frequencyEdge 4) q11EdgeS005G032082Y] = q11EdgeS005G032082FE
  rw [q11EdgeS005G032082F00_exact, q11EdgeS005G032082F01_exact, q11EdgeS005G032082F02_exact, q11EdgeS005G032082F03_exact, q11EdgeS005G032082F04_exact]
  rfl
def q11EdgeS005G032082W : QI := ⟨((-3272738287227500766650189952539612340872362927112143 : Rat) / 2403641262415295149485588480000000000000000000000000), ((-3272738286039520349909873319629194041180820717794947 : Rat) / 2403641262415295149485588480000000000000000000000000)⟩
def q11EdgeS005G032082D : QI := ⟨((36871391174083620794501073995782495766779851191 : Rat) / 16408857684755081553821617356800000000000000000), ((27653543413559446980975195097077651883575759823 : Rat) / 12306643263566311165366213017600000000000000000)⟩
theorem q11EdgeS005G032082WCore_exact : q11WIcore q11EdgeS005G032082X q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 = q11EdgeS005G032082W := by
  exact q11WICore082_exact q11EdgeS005G032082X q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G032082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G032082X = (Li2Lean.P0.Q11Data.N3.frac (-385300049115959136319) (5969507650572297845000)) := by unfold q11EdgeS005G032082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G032082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (277666012429) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (277666012431) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G032082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (89421688139) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (357686752599) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G032082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (417038303149) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (26064893947) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G032082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14268107249) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (228289715987) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G032082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (238883450561) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (477766901125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G032082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (482151637935) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (241075818969) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G032082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (235593857209) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (471187714429) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G032082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (446175234921) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (223087617463) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G032082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (408255728465) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (102063932117) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G032082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-355397492011) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-355397491949) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G032082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-360235319347) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-22514707459) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G032082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (189677577101) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (379355154233) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G032082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (392263997073) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1569055988387) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G032082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3078535557391) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3078535557399) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G032082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (62627458309) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (15656864585) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G032082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10583032009) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-1322879001) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G032082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-341833405669) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-170916702793) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G032082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((277666012429 : Int) * (274877906944) - (102063932117) * (1099511627776)) * (1099511627776) = (-130589716039) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (277666012429) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (102063932117) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-130589716039) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((277666012431 : Int) * (1099511627776) - (408255728465) * (1099511627776)) * (549755813888) = (-65294858017) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (277666012431) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (408255728465) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-65294858017) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-130589716039) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-65294858017) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((62627458309 : Int) * (34359738368) - (-1322879001) * (1099511627776)) * (1099511627776) = (104959586341) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (62627458309) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-1322879001) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (104959586341) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((15656864585 : Int) * (274877906944) - (-10583032009) * (274877906944)) * (137438953472) = (13119948297) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (15656864585) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-10583032009) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (13119948297) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (104959586341) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (13119948297) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-130589716039 : Int) * (1099511627776) + (104959586341) * (1099511627776)) * (549755813888) = (-12815064849) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-130589716039) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (104959586341) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-12815064849) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-65294858017 : Int) * (137438953472) + (13119948297) * (549755813888)) * (549755813888) = (-12815064829) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-65294858017) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (13119948297) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-12815064829) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12815064849) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-12815064829) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (391217653387906111569920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-385300049115959136319 : Int) * (157148464642155793327314923)) * (391217653387906111569920000000000000000000000000) = (-60549311145120194868409608062808928742399988437) * (5969507650572297845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-385300049115959136319) (5969507650572297845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-60549311145120194868409608062808928742399988437) (391217653387906111569920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-385300049115959136319 : Int) * (1257187716482548928405104471)) * (3129741227103248892559360000000000000000000000000) = (-484394488908706611553556458899933959608125382249) * (5969507650572297845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-385300049115959136319) (5969507650572297845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-484394488908706611553556458899933959608125382249) (3129741227103248892559360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (5969507650572297845000) := by decide +kernel
      have hN3W0077 : (-385300049115959136319 : Int) * 1 < (0 : Int) * (5969507650572297845000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-385300049115959136319) (5969507650572297845000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-60549311145120194868409608062808928742399988437) (391217653387906111569920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-484394488908706611553556458899933959608125382249) (3129741227103248892559360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((-355397492011 : Int) * (274877906944) - (15656864585) * (1099511627776)) * (1099511627776) = (-418024950351) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-355397492011) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (15656864585) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-418024950351) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-355397491949 : Int) * (1099511627776) - (62627458309) * (1099511627776)) * (549755813888) = (-209012475129) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-355397491949) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (62627458309) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-209012475129) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-418024950351) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-209012475129) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (391217653387906111569920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (24451103336744131973120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-60549311145120194868409608062808928742399988437 : Int) * (1099511627776) + (-418024950351) * (391217653387906111569920000000000000000000000000)) * (24451103336744131973120000000000000000000000000) = (-13080433051970930094501036645993914321958470957) * (391217653387906111569920000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-60549311145120194868409608062808928742399988437) (391217653387906111569920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-418024950351) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-13080433051970930094501036645993914321958470957) (24451103336744131973120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-484394488908706611553556458899933959608125382249 : Int) * (549755813888) + (-209012475129) * (3129741227103248892559360000000000000000000000000)) * (3129741227103248892559360000000000000000000000000) = (-1674295430135301179753136457874734069471406632249) * (3129741227103248892559360000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-484394488908706611553556458899933959608125382249) (3129741227103248892559360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-209012475129) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1674295430135301179753136457874734069471406632249) (3129741227103248892559360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13080433051970930094501036645993914321958470957) (24451103336744131973120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1674295430135301179753136457874734069471406632249) (3129741227103248892559360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (24451103336744131973120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (24451103336744131973120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-13080433051970930094501036645993914321958470957 : Int) * (2000000000000000000000) + (1693147180559945309417) * (24451103336744131973120000000000000000000000000)) * (24451103336744131973120000000000000000000000000) = (7619225286123168933157062316329966241477049043) * (24451103336744131973120000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-13080433051970930094501036645993914321958470957) (24451103336744131973120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7619225286123168933157062316329966241477049043) (24451103336744131973120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-1674295430135301179753136457874734069471406632249 : Int) * (1000000000000000000000) + (846573590279972654709) * (3129741227103248892559360000000000000000000000000)) * (3129741227103248892559360000000000000000000000000) = (975260837140743495788665079916274267094619607751) * (3129741227103248892559360000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-1674295430135301179753136457874734069471406632249) (3129741227103248892559360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (975260837140743495788665079916274267094619607751) (3129741227103248892559360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7619225286123168933157062316329966241477049043) (24451103336744131973120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (975260837140743495788665079916274267094619607751) (3129741227103248892559360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((277666012429 : Int) * (1099511627776) - (357686752599) * (1099511627776)) * (549755813888) = (-40010370085) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (277666012429) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (357686752599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-40010370085) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((277666012431 : Int) * (274877906944) - (89421688139) * (1099511627776)) * (1099511627776) = (-80020740125) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (277666012431) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (89421688139) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-80020740125) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-40010370085) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-80020740125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-40010370085)) * (10307921510400000000000) = (-56014518119) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-40010370085) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-80020740125)) * (824633720832000000000) = (-4481161447) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-80020740125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((89421688139 : Int) * (68719476736) - (26064893947) * (274877906944)) * (274877906944) = (-14837887649) * (274877906944) * (68719476736) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (89421688139) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (26064893947) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-14837887649) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((357686752599 : Int) * (1099511627776) - (417038303149) * (1099511627776)) * (549755813888) = (-29675775275) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (357686752599) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (417038303149) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-29675775275) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14837887649) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-29675775275) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-14837887649)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-14837887649) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-29675775275)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-29675775275) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((417038303149 : Int) * (549755813888) - (228289715987) * (1099511627776)) * (1099511627776) = (-39541128825) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (417038303149) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (228289715987) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-39541128825) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((26064893947 : Int) * (34359738368) - (14268107249) * (68719476736)) * (68719476736) = (-2471320551) * (68719476736) * (34359738368) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (26064893947) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (14268107249) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-2471320551) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-39541128825) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2471320551) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-39541128825)) * (219902325555200000000) = (-2271298457888813903) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-39541128825) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2271298457888813903) (219902325555200000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-2471320551)) * (343597383680000000000) = (-3548903839643501801) * (15000000000) * (68719476736) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2471320551) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-3548903839643501801) (343597383680000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2271298457888813903) (219902325555200000000)), (Li2Lean.P0.Q11Data.N3.frac (-3548903839643501801) (343597383680000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((14268107249 : Int) * (1099511627776) - (477766901125) * (34359738368)) * (1099511627776) = (-21187469157) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (14268107249) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (477766901125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-21187469157) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((228289715987 : Int) * (549755813888) - (238883450561) * (549755813888)) * (274877906944) = (-5296867287) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (228289715987) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (238883450561) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5296867287) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21187469157) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5296867287) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-21187469157)) * (137438953472000000000000) = (-1461505510069820407351) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-21187469157) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1461505510069820407351) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-5296867287)) * (34359738368000000000000) = (-365376377362250750941) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5296867287) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-365376377362250750941) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1461505510069820407351) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-365376377362250750941) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((238883450561 : Int) * (549755813888) - (241075818969) * (549755813888)) * (68719476736) = (-274046051) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (238883450561) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (241075818969) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-274046051) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((477766901125 : Int) * (1099511627776) - (482151637935) * (1099511627776)) * (549755813888) = (-2192368405) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (477766901125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (482151637935) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2192368405) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-274046051) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-2192368405) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-274046051)) * (515396075520000000000) = (-1429721223265777687) * (7500000000) * (68719476736) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-274046051) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-1429721223265777687) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-2192368405)) * (824633720832000000000) = (-2287553954094993997) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2192368405) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2287553954094993997) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1429721223265777687) (515396075520000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2287553954094993997) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((482151637935 : Int) * (1099511627776) - (471187714429) * (1099511627776)) * (549755813888) = (5481961753) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (482151637935) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (471187714429) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5481961753) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((241075818969 : Int) * (549755813888) - (235593857209) * (549755813888)) * (17179869184) = (171311305) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (241075818969) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (235593857209) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (171311305) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5481961753) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (171311305) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (5481961753)) * (51539607552000000000000) = (440830318171852543843) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5481961753) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (440830318171852543843) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (322122547200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (171311305)) * (322122547200000000000) = (2755189492092221591) * (93750000000) * (17179869184) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (171311305) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (2755189492092221591) (322122547200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (440830318171852543843) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2755189492092221591) (322122547200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((235593857209 : Int) * (549755813888) - (223087617463) * (549755813888)) * (274877906944) = (6253119873) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (235593857209) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (223087617463) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6253119873) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((471187714429 : Int) * (1099511627776) - (446175234921) * (1099511627776)) * (274877906944) = (6253119877) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (471187714429) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (446175234921) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6253119877) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6253119873) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (6253119877) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (6253119873)) * (8589934592000000000000) = (195409996029165626709) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6253119873) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (195409996029165626709) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (6253119877)) * (25769803776000000000000) = (586229988462496880123) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6253119877) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (586229988462496880123) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (195409996029165626709) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (586229988462496880123) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((446175234921 : Int) * (274877906944) - (102063932117) * (1099511627776)) * (1099511627776) = (37919506453) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (446175234921) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (102063932117) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (37919506453) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((223087617463 : Int) * (1099511627776) - (408255728465) * (549755813888)) * (1099511627776) = (37919506461) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (223087617463) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (408255728465) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37919506461) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37919506453) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (37919506461) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (37919506453)) * (103079215104000000000000) = (3554953729930830493547) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (37919506453) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3554953729930830493547) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (37919506461)) * (34359738368000000000000) = (1184984576893610164513) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (37919506461) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1184984576893610164513) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3554953729930830493547) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1184984576893610164513) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((-360235319347 : Int) * (1099511627776) - (-355397491949) * (1099511627776)) * (549755813888) = (-2418913699) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-360235319347) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-355397491949) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2418913699) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-22514707459 : Int) * (1099511627776) - (-355397492011) * (68719476736)) * (1099511627776) = (-4837827333) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-22514707459) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-355397492011) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4837827333) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2418913699) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-4837827333) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-2418913699)) * (103079215104000000000000) = (-352941619468669595909) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2418913699) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-4837827333)) * (68719476736000000000000) = (-235294409817748346801) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4837827333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((189677577101 : Int) * (68719476736) - (-22514707459) * (549755813888)) * (549755813888) = (369795236773) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (189677577101) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-22514707459) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (369795236773) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((379355154233 : Int) * (1099511627776) - (-360235319347) * (1099511627776)) * (274877906944) = (184897618395) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (379355154233) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-360235319347) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (184897618395) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (369795236773) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (184897618395) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (369795236773)) * (164926744166400000000000) = (24113558831578325756113) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (369795236773) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24113558831578325756113) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (184897618395)) * (5497558138880000000000) = (803785294422895316833) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (184897618395) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (803785294422895316833) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24113558831578325756113) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (803785294422895316833) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((392263997073 : Int) * (1099511627776) - (379355154233) * (274877906944)) * (1099511627776) = (1189700834059) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (392263997073) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (379355154233) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1189700834059) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1569055988387 : Int) * (549755813888) - (189677577101) * (1099511627776)) * (1099511627776) = (1189700834185) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1569055988387) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (189677577101) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1189700834185) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1189700834059) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1189700834185) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1189700834059)) * (549755813888000000000000) = (2652055626599764762751) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1189700834059) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2652055626599764762751) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1189700834185)) * (109951162777600000000000) = (530411125376128252993) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1189700834185) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (530411125376128252993) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2652055626599764762751) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (530411125376128252993) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3078535557391 : Int) * (1099511627776) - (1569055988387) * (1099511627776)) * (274877906944) = (377369892251) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3078535557391) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1569055988387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (377369892251) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3078535557399 : Int) * (274877906944) - (392263997073) * (1099511627776)) * (1099511627776) = (1509479569107) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3078535557399) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (392263997073) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1509479569107) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (377369892251) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1509479569107) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (377369892251)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (377369892251) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1509479569107)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1509479569107) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-12815064849 : Int) * (3129741227103248892559360000000000000000000000000) - (975260837140743495788665079916274267094619607751) * (549755813888)) * (3129741227103248892559360000000000000000000000000) = (-1048216567253473168074334359401023107426650857751) * (549755813888) * (3129741227103248892559360000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-12815064849) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (975260837140743495788665079916274267094619607751) (3129741227103248892559360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1048216567253473168074334359401023107426650857751) (3129741227103248892559360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (24451103336744131973120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (195608826693953055784960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-12815064829 : Int) * (24451103336744131973120000000000000000000000000) - (7619225286123168933157062316329966241477049043) * (549755813888)) * (195608826693953055784960000000000000000000000000) = (-65513535413914748323184058949781976178154282969) * (549755813888) * (24451103336744131973120000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-12815064829) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (7619225286123168933157062316329966241477049043) (24451103336744131973120000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-65513535413914748323184058949781976178154282969) (195608826693953055784960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1048216567253473168074334359401023107426650857751) (3129741227103248892559360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-65513535413914748323184058949781976178154282969) (195608826693953055784960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (10307921510400000000000) + (-56014518119) * (1)) * (10307921510400000000000) = (-56014518119) * (1) * (10307921510400000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (824633720832000000000) + (-4481161447) * (1)) * (824633720832000000000) = (-4481161447) * (1) * (824633720832000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-56014518119 : Int) * (1) + (0) * (10307921510400000000000)) * (10307921510400000000000) = (-56014518119) * (10307921510400000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-4481161447 : Int) * (1) + (0) * (824633720832000000000)) * (824633720832000000000) = (-4481161447) * (824633720832000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-56014518119 : Int) * (219902325555200000000) + (-2271298457888813903) * (10307921510400000000000)) * (82463372083200000000000) = (-851736922156421358577) * (10307921510400000000000) * (219902325555200000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-56014518119) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2271298457888813903) (219902325555200000000)) = (Li2Lean.P0.Q11Data.N3.frac (-851736922156421358577) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-4481161447 : Int) * (343597383680000000000) + (-3548903839643501801) * (824633720832000000000)) * (4123168604160000000000) = (-42586846098127828847) * (824633720832000000000) * (343597383680000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-4481161447) (824633720832000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-3548903839643501801) (343597383680000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-42586846098127828847) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-851736922156421358577) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (-42586846098127828847) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-851736922156421358577 : Int) * (137438953472000000000000) + (-1461505510069820407351) * (82463372083200000000000)) * (206158430208000000000000) = (-4321600570495784007469) * (82463372083200000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-851736922156421358577) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1461505510069820407351) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4321600570495784007469) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-42586846098127828847 : Int) * (34359738368000000000000) + (-365376377362250750941) * (4123168604160000000000)) * (51539607552000000000000) = (-1080400142269973986999) * (4123168604160000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-42586846098127828847) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-365376377362250750941) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1080400142269973986999) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4321600570495784007469) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1080400142269973986999) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-4321600570495784007469 : Int) * (515396075520000000000) + (-1429721223265777687) * (206158430208000000000000)) * (206158430208000000000000) = (-4893489059802095082269) * (206158430208000000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-4321600570495784007469) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1429721223265777687) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4893489059802095082269) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-1080400142269973986999 : Int) * (824633720832000000000) + (-2287553954094993997) * (51539607552000000000000)) * (103079215104000000000000) = (-2446744528801822223623) * (51539607552000000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-1080400142269973986999) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2287553954094993997) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2446744528801822223623) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4893489059802095082269) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2446744528801822223623) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-4893489059802095082269 : Int) * (51539607552000000000000) + (440830318171852543843) * (206158430208000000000000)) * (206158430208000000000000) = (-3130167787114684906897) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-4893489059802095082269) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (440830318171852543843) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3130167787114684906897) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (322122547200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2446744528801822223623 : Int) * (322122547200000000000) + (2755189492092221591) * (103079215104000000000000)) * (34359738368000000000000) = (-521694630444103771501) * (103079215104000000000000) * (322122547200000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2446744528801822223623) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2755189492092221591) (322122547200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-521694630444103771501) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3130167787114684906897) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-521694630444103771501) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-3130167787114684906897 : Int) * (8589934592000000000000) + (195409996029165626709) * (206158430208000000000000)) * (206158430208000000000000) = (1559672117585290134119) * (206158430208000000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-3130167787114684906897) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (195409996029165626709) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1559672117585290134119) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-521694630444103771501 : Int) * (25769803776000000000000) + (586229988462496880123) * (34359738368000000000000)) * (103079215104000000000000) = (779836062517676205989) * (34359738368000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-521694630444103771501) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (586229988462496880123) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (779836062517676205989) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1559672117585290134119) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (779836062517676205989) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1559672117585290134119 : Int) * (103079215104000000000000) + (3554953729930830493547) * (206158430208000000000000)) * (68719476736000000000000) = (2889859859148983707071) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1559672117585290134119) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3554953729930830493547) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((779836062517676205989 : Int) * (34359738368000000000000) + (1184984576893610164513) * (103079215104000000000000)) * (12884901888000000000000) = (541848724149813337441) * (103079215104000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (779836062517676205989) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1184984576893610164513) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (2889859859148983707071)) * (34359738368000000000000) = (2889859859148983707071) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (541848724149813337441)) * (6442450944000000000000) = (541848724149813337441) * (1) * (12884901888000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (3129741227103248892559360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (4694611840654873338839040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-1048216567253473168074334359401023107426650857751 : Int) * (6442450944000000000000) - (541848724149813337441) * (3129741227103248892559360000000000000000000000000)) * (4694611840654873338839040000000000000000000000000) = (-1967169834311014112594047749284608649744102263189) * (3129741227103248892559360000000000000000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-1048216567253473168074334359401023107426650857751) (3129741227103248892559360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (541848724149813337441) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1967169834311014112594047749284608649744102263189) (4694611840654873338839040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (195608826693953055784960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (50075859633651982280949760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-65513535413914748323184058949781976178154282969 : Int) * (34359738368000000000000) - (2889859859148983707071) * (195608826693953055784960000000000000000000000000)) * (50075859633651982280949760000000000000000000000000) = (-20983144884876150497206960034173200687250806986939) * (195608826693953055784960000000000000000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-65513535413914748323184058949781976178154282969) (195608826693953055784960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2889859859148983707071) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20983144884876150497206960034173200687250806986939) (50075859633651982280949760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1967169834311014112594047749284608649744102263189) (4694611840654873338839040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20983144884876150497206960034173200687250806986939) (50075859633651982280949760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (-352941619468669595909) * (1)) * (103079215104000000000000) = (-352941619468669595909) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (-235294409817748346801) * (1)) * (68719476736000000000000) = (-235294409817748346801) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-352941619468669595909 : Int) * (164926744166400000000000) + (24113558831578325756113) * (103079215104000000000000)) * (824633720832000000000000) = (117744261202142272013293) * (103079215104000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-352941619468669595909) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (24113558831578325756113) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (117744261202142272013293) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-235294409817748346801 : Int) * (5497558138880000000000) + (803785294422895316833) * (68719476736000000000000)) * (137438953472000000000000) = (19624043540936886227223) * (68719476736000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-235294409817748346801) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (803785294422895316833) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19624043540936886227223) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117744261202142272013293) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (19624043540936886227223) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((117744261202142272013293 : Int) * (549755813888000000000000) + (2652055626599764762751) * (824633720832000000000000)) * (1649267441664000000000000) = (243444689284083838314839) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (117744261202142272013293) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2652055626599764762751) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((19624043540936886227223 : Int) * (109951162777600000000000) + (530411125376128252993) * (137438953472000000000000)) * (549755813888000000000000) = (81148229790628186173857) * (137438953472000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (19624043540936886227223) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (530411125376128252993) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((243444689284083838314839 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (243444689284083838314839) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((81148229790628186173857 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (81148229790628186173857) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (4694611840654873338839040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-1967169834311014112594047749284608649744102263189 : Int) * (549755813888000000000000) - (81148229790628186173857) * (4694611840654873338839040000000000000000000000000)) * (2403641262415295149485588480000000000000000000000000) = (-1361987082046306959563097445423959245200839489612143) * (4694611840654873338839040000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1967169834311014112594047749284608649744102263189) (4694611840654873338839040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (81148229790628186173857) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1361987082046306959563097445423959245200839489612143) (2403641262415295149485588480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (50075859633651982280949760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-20983144884876150497206960034173200687250806986939 : Int) * (1649267441664000000000000) - (243444689284083838314839) * (50075859633651982280949760000000000000000000000000)) * (2403641262415295149485588480000000000000000000000000) = (-1361987081225162247087557688204098005844961342794947) * (50075859633651982280949760000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-20983144884876150497206960034173200687250806986939) (50075859633651982280949760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (243444689284083838314839) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1361987081225162247087557688204098005844961342794947) (2403641262415295149485588480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1361987082046306959563097445423959245200839489612143) (2403641262415295149485588480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1361987081225162247087557688204098005844961342794947) (2403641262415295149485588480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-170916702793) * (51539607552000000000000)) * (51539607552000000000000) = (20485454457269208314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-170916702793) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-341833405669) * (103079215104000000000000)) * (103079215104000000000000) = (40970908922404219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-341833405669) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G032082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20485454457269208314171)) * (25769803776000000000000) = (20485454457269208314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (40970908922404219454039)) * (51539607552000000000000) = (40970908922404219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G032082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-1361987082046306959563097445423959245200839489612143 : Int) * (51539607552000000000000) - (40970908922404219454039) * (2403641262415295149485588480000000000000000000000000)) * (2403641262415295149485588480000000000000000000000000) = (-3272738287227500766650189952539612340872362927112143) * (2403641262415295149485588480000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-1361987082046306959563097445423959245200839489612143) (2403641262415295149485588480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (40970908922404219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3272738287227500766650189952539612340872362927112143) (2403641262415295149485588480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (2403641262415295149485588480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-1361987081225162247087557688204098005844961342794947 : Int) * (25769803776000000000000) - (20485454457269208314171) * (2403641262415295149485588480000000000000000000000000)) * (2403641262415295149485588480000000000000000000000000) = (-3272738286039520349909873319629194041180820717794947) * (2403641262415295149485588480000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-1361987081225162247087557688204098005844961342794947) (2403641262415295149485588480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20485454457269208314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3272738286039520349909873319629194041180820717794947) (2403641262415295149485588480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G032082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3272738287227500766650189952539612340872362927112143) (2403641262415295149485588480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3272738286039520349909873319629194041180820717794947) (2403641262415295149485588480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G032082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3272738287227500766650189952539612340872362927112143) (2403641262415295149485588480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3272738286039520349909873319629194041180820717794947) (2403641262415295149485588480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G032082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G032082FS48.v))) q11EdgeS005G032082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082E0.g q11EdgeS005G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F00.g q11EdgeS005G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P00.g q11EdgeS005G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P01.g q11EdgeS005G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P02.g q11EdgeS005G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P03.g q11EdgeS005G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P04.g q11EdgeS005G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P05.g q11EdgeS005G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P06.g q11EdgeS005G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082P07.g q11EdgeS005G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F01.g q11EdgeS005G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F02.g q11EdgeS005G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F03.g q11EdgeS005G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G032082F04.g q11EdgeS005G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G032082FS48.v))) = q11EdgeS005G032082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G032082DCore_exact : q11DIcore q11EdgeS005G032082Xp q11EdgeS005G032082Yp q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 = q11EdgeS005G032082D := by
  refine q11DICore082_exact q11EdgeS005G032082Xp q11EdgeS005G032082Yp q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 q11EdgeGlobals082L11 q11EdgeS005G032082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G032082Xp = N3.frac (-549258965844840000) (1193901530114459569) := by simp only [q11EdgeS005G032082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G032082Yp = N3.frac (-1113901530114459569) (1042708759925292200) := by simp only [q11EdgeS005G032082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082FS48.c0 = N3.frac (1893773707654814614103584363223202379577363286193620842348619270232726493842146094896897872876566844834748545644164232639048436834470881696287663393600749651612751221199418933913824550549302904114028585098994042234972886645931387097261373083666223362023968386797892754978659541942047820287214684363644893868564996197143258919947731028984108340589018765197114745606360204547317207335168150217319405672014467928399397068031155866642074568784932682768329145294531620084060283875049949637090926915202569815085716882059012623804576078117343673272442243974211645870432070132375176483239702508351738246276599791412413276581244539402316812943815569543304335907986880314664558651065902587968315534582803507913702415986035004913702638866011103080434124225177486680537219674382983065899813727143176717431805638984762613091790070546158378437692008141346564255600805722853939779841) (4948669180413520121217788624815718544756986511808885422961759146636204617640346394182105901997317878253030591191555764092174955254130343889546391523643669966776253589913171075104715663048738678789638097788281525920010369314964361833232917039505713921476041062926387283697357491086084401895272848207342721180817237593298695496977994882079351136547354711030740440644957778248551991417507649378013825073946224753180359043350588416713847237966114023679511156137576848962313462252112039919227974227107557010120623526776547005939402271211291022862518235800641364137392908956113564293898172411291587387259747868833934326815166775249172041697005681253779954241993364416798809846132600000802092676961330959521838655067763464228890879623454059468592946299766797024346731424763051151867393382376318489415567245883156783562191698704217642505193842779439071616901285722853939779841) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082FS48.c1 = N3.frac (-4073959793078758799570207055778092966565775203430332919309773612072748158412705452637950249805185817330083120766422150551775616563945777566663353315771234729601202181510473227091413388166178508051917548701827564066194138287480481865679024230783688136059042283330650802807102670862795019827562582718204948733701440484870846614028193017519965457852870354393691371539291603172396421539313644987783278191970248092251590782090697979076553371975195793163117195937505775895302432175317994025212405225837151115567459166664003504236484433358484126882025715817667984102002110692141730098977387631713737241694888605233677538982777484548946613113661633342964848509201796835158815820759021392793271176023189859013343805161764400156221459083037637952435712741953966193976368765020353602785310823061641827640946290779651687823362591736575152523863990853803648344599255436728376037204468453882555748529) (5908223706525970246921418057231498179764249523696183259949199812543044701799662330074923180305415819797616193461239304241567409303043778040137632477476472327450726102640781819055429249008605957837235328263610348205461594248467718835492030605620831855547125271860087559267675332783717794000535715780759945395355977114656342383545704440893049000018134061841179257433587374823438892159436087190853878718947341364551181042231759112482100455667476972214866446719934531530883705758998306323261868277409908531723077005193850645394074988492699729551290979785699483149302304676592736407011396190178189601862241313686660340819548295796721763573418978767069504519704901210441938969483503858536913387167135965512541409991771152167568963295073392913995539472574935280478462286440896043119878078298657071980780150783023973979082669042219207369006571684292327651186377082513128949063748453882555748529) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G032082FS48.s0 = N3.frac (4571974168930742954051087352184268311970197844913941330831127055917924827384446214501397917908646577572325092375251971301583037535327246059697805716505834345882084189344158601660045078193133622496308470992889741237415134068001156687123572796546895359240579095189386315295929667070261702365247485959286055063709675213706875556697513130726395613753205515922665692723003889901682058716291616323587752532510837026180257422308092239436190618453167345082710235934952895772887570928461917926684061151520404890851095794831086261082576060889839798139136662674301970713778914757812806198814306779586887679436233333917848576228336966674363445797192539544743194511584366908455685334158686242494165579615762102252168904911513498676688424887818476899284752439513600314354926964744995182921092148213496764131243305974668213321008445099291426699885220319397509673276834015814400000000) (4948669180413520121217788624815718544756986511808885422961759146636204617640346394182105901997317878253030591191555764092174955254130343889546391523643669966776253589913171075104715663048738678789638097788281525920010369314964361833232917039505713921476041062926387283697357491086084401895272848207342721180817237593298695496977994882079351136547354711030740440644957778248551991417507649378013825073946224753180359043350588416713847237966114023679511156137576848962313462252112039919227974227107557010120623526776547005939402271211291022862518235800641364137392908956113564293898172411291587387259747868833934326815166775249172041697005681253779954241993364416798809846132600000802092676961330959521838655067763464228890879623454059468592946299766797024346731424763051151867393382376318489415567245883156783562191698704217642505193842779439071616901285722853939779841) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G032082FS48.s1 = N3.frac (-4279013784826259587485286512005188716884142649207519944734921003159456896461344865607531176001416461828752587153640540803630446895056429220446026775566212917350263232666596378357107636660474230250504223990614231249273941197286738453803448160862578216640520907625540925703291267633847731546211118807940299327991668766600217181514417967537346208715181201151641917463657336974533918360449050250007548381594458439588893571375683462417236844004690679322255076532953926894229683808161643007352717327146807387571579520258663152996048977828053587800920105888017270371036684334358120685086343289099805320177439662407848505849946292254425611309006433545083274793382225340845019194527904838882060754584953946553047306293885774565656040109358516740426660515291615647386434768078650321612434820968809018522367930791499983843704517079233057261593735107378767399525561003388959878399294062326800000000) (5908223706525970246921418057231498179764249523696183259949199812543044701799662330074923180305415819797616193461239304241567409303043778040137632477476472327450726102640781819055429249008605957837235328263610348205461594248467718835492030605620831855547125271860087559267675332783717794000535715780759945395355977114656342383545704440893049000018134061841179257433587374823438892159436087190853878718947341364551181042231759112482100455667476972214866446719934531530883705758998306323261868277409908531723077005193850645394074988492699729551290979785699483149302304676592736407011396190178189601862241313686660340819548295796721763573418978767069504519704901210441938969483503858536913387167135965512541409991771152167568963295073392913995539472574935280478462286440896043119878078298657071980780150783023973979082669042219207369006571684292327651186377082513128949063748453882555748529) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G032082FS48.v.lo = N3.frac (-341833405669) (1099511627776) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G032082FS48.v.hi = N3.frac (-170916702793) (549755813888) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G032082FS48.d.lo = N3.frac (56554771095) (1099511627776) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G032082FS48.d.hi = N3.frac (56554771947) (1099511627776) := by simp only [q11LiteralS005G032082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G032082P00.g.lo = N3.frac (277666012429) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G032082P00.g.hi = N3.frac (277666012431) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G032082P00.l.lo = N3.frac (-1444736969121) (2199023255552) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G032082P00.l.hi = N3.frac (-1444736969119) (2199023255552) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G032082P00.a.lo = N3.frac (-716843434961) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G032082P00.a.hi = N3.frac (-716843434959) (1099511627776) := by simp only [q11EdgeS005G032082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G032082PE.getD 0 dflt).g.lo = q11EdgeS005G032082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G032082PE.getD 0 dflt).g.lo = N3.frac (277666012429) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G032082PE.getD 0 dflt).g.hi = q11EdgeS005G032082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G032082PE.getD 0 dflt).g.hi = N3.frac (277666012431) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G032082PE.getD 0 dflt).l.lo = q11EdgeS005G032082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G032082PE.getD 0 dflt).l.lo = N3.frac (-1444736969121) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G032082PE.getD 0 dflt).l.hi = q11EdgeS005G032082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G032082PE.getD 0 dflt).l.hi = N3.frac (-1444736969119) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G032082PE.getD 0 dflt).a.lo = q11EdgeS005G032082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G032082PE.getD 0 dflt).a.lo = N3.frac (-716843434961) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G032082PE.getD 0 dflt).a.hi = q11EdgeS005G032082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G032082PE.getD 0 dflt).a.hi = N3.frac (-716843434959) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (1193901530114459569 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-549258965844840000 : Int) * 1 < (0 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge38 : q11EdgeS005G032082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-549258965844840000 : Int) * (-1444736969119 : Int) * (41022144211887703884554043392 : Int) = (12398980212126726294148374375 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) = N3.frac (12398980212126726294148374375) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-549258965844840000 : Int) * (-1444736969121 : Int) * (41022144211887703884554043392 : Int) = (12398980212143890636831025625 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) = N3.frac (12398980212143890636831025625) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1042708759925292200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-1113901530114459569 : Int) * 1 < (0 : Int) * 1042708759925292200 := by decide +kernel
  have hBridge52 : q11EdgeS005G032082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-1113901530114459569 : Int) * (-716843434959 : Int) * (1146470405921752422974436147200 : Int) = (798492999053335177875886672671 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi) = N3.frac (798492999053335177875886672671) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-1113901530114459569 : Int) * (-716843434961 : Int) * (1146470405921752422974436147200 : Int) = (798492999055562980936115591809 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo) = N3.frac (798492999055562980936115591809) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((12398980212126726294148374375 : Int) * 1146470405921752422974436147200 + (798492999053335177875886672671 : Int) * 41022144211887703884554043392) * (262541722956081304861145877708800 : Int) = (262208370140824804016127644041659 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) = N3.frac (262208370140824804016127644041659) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((12398980212143890636831025625 : Int) * 1146470405921752422974436147200 + (798492999055562980936115591809 : Int) * 41022144211887703884554043392) * (262541722956081304861145877708800 : Int) = (262208370141444822710089034524261 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) = N3.frac (262208370141444822710089034524261) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G032082P01.g.lo = N3.frac (89421688139) (274877906944) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G032082P01.g.hi = N3.frac (357686752599) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G032082P01.l.lo = N3.frac (-1114164584363) (2199023255552) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G032082P01.l.hi = N3.frac (-1114164584177) (2199023255552) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G032082P01.a.lo = N3.frac (-899001361247) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G032082P01.a.hi = N3.frac (-899001361245) (1099511627776) := by simp only [q11EdgeS005G032082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G032082PE.getD 1 dflt).g.lo = q11EdgeS005G032082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G032082PE.getD 1 dflt).g.lo = N3.frac (89421688139) (274877906944) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G032082PE.getD 1 dflt).g.hi = q11EdgeS005G032082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G032082PE.getD 1 dflt).g.hi = N3.frac (357686752599) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G032082PE.getD 1 dflt).l.lo = q11EdgeS005G032082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G032082PE.getD 1 dflt).l.lo = N3.frac (-1114164584363) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G032082PE.getD 1 dflt).l.hi = q11EdgeS005G032082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G032082PE.getD 1 dflt).l.hi = N3.frac (-1114164584177) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G032082PE.getD 1 dflt).a.lo = q11EdgeS005G032082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G032082PE.getD 1 dflt).a.lo = N3.frac (-899001361247) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G032082PE.getD 1 dflt).a.hi = q11EdgeS005G032082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G032082PE.getD 1 dflt).a.hi = N3.frac (-899001361245) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-549258965844840000 : Int) * (-1114164584177 : Int) * (41022144211887703884554043392 : Int) = (9561951363843831314079635625 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) = N3.frac (9561951363843831314079635625) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-549258965844840000 : Int) * (-1114164584363 : Int) * (41022144211887703884554043392 : Int) = (9561951365440115183566201875 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) = N3.frac (9561951365440115183566201875) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (17638006244950037276529786880 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1113901530114459569 : Int) * (-899001361245 : Int) * (17638006244950037276529786880 : Int) = (15406138336396730972131015437 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi) = N3.frac (15406138336396730972131015437) (17638006244950037276529786880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1113901530114459569 : Int) * (-899001361247 : Int) * (1146470405921752422974436147200 : Int) = (1001398991868015316248744922543 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo) = N3.frac (1001398991868015316248744922543) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (17638006244950037276529786880 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((9561951363843831314079635625 : Int) * 17638006244950037276529786880 + (15406138336396730972131015437 : Int) * 41022144211887703884554043392) * (52508344591216260972229175541760 : Int) = (58103371573173172186055966555949 : Int) * 41022144211887703884554043392 * 17638006244950037276529786880 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) = N3.frac (58103371573173172186055966555949) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((9561951365440115183566201875 : Int) * 1146470405921752422974436147200 + (1001398991868015316248744922543 : Int) * 41022144211887703884554043392) * (262541722956081304861145877708800 : Int) = (290516857876592244595786279262347 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) = N3.frac (290516857876592244595786279262347) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G032082P02.g.lo = N3.frac (417038303149) (1099511627776) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G032082P02.g.hi = N3.frac (26064893947) (68719476736) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G032082P02.l.lo = N3.frac (-196915349461) (549755813888) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G032082P02.l.hi = N3.frac (-393830698921) (1099511627776) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G032082P02.a.lo = N3.frac (-516914645453) (549755813888) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G032082P02.a.hi = N3.frac (-129228661363) (137438953472) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G032082PE.getD 2 dflt).g.lo = q11EdgeS005G032082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G032082PE.getD 2 dflt).g.lo = N3.frac (417038303149) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G032082PE.getD 2 dflt).g.hi = q11EdgeS005G032082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G032082PE.getD 2 dflt).g.hi = N3.frac (26064893947) (68719476736) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G032082PE.getD 2 dflt).l.lo = q11EdgeS005G032082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G032082PE.getD 2 dflt).l.lo = N3.frac (-196915349461) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G032082PE.getD 2 dflt).l.hi = q11EdgeS005G032082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G032082PE.getD 2 dflt).l.hi = N3.frac (-393830698921) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G032082PE.getD 2 dflt).a.lo = q11EdgeS005G032082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G032082PE.getD 2 dflt).a.lo = N3.frac (-516914645453) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G032082PE.getD 2 dflt).a.hi = q11EdgeS005G032082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G032082PE.getD 2 dflt).a.hi = N3.frac (-129228661363) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-549258965844840000 : Int) * (-393830698921 : Int) * (20511072105943851942277021696 : Int) = (3379922537614046944397150625 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) = N3.frac (3379922537614046944397150625) (20511072105943851942277021696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-549258965844840000 : Int) * (-196915349461 : Int) * (10255536052971925971138510848 : Int) = (1689961268811314557869238125 : Int) * 1193901530114459569 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) = N3.frac (1689961268811314557869238125) (10255536052971925971138510848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (143308800740219052871804518400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-1113901530114459569 : Int) * (-129228661363 : Int) * (143308800740219052871804518400 : Int) = (143948003626889042272055932547 : Int) * 1042708759925292200 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi) = N3.frac (143948003626889042272055932547) (143308800740219052871804518400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-1113901530114459569 : Int) * (-516914645453 : Int) * (573235202960876211487218073600 : Int) = (575792014508670070618338189757 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo) = N3.frac (575792014508670070618338189757) (573235202960876211487218073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (143308800740219052871804518400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((3379922537614046944397150625 : Int) * 143308800740219052871804518400 + (143948003626889042272055932547 : Int) * 20511072105943851942277021696) * (32817715369510163107643234713600 : Int) = (38371968890740065791336249553263 : Int) * 20511072105943851942277021696 * 143308800740219052871804518400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) = N3.frac (38371968890740065791336249553263) (32817715369510163107643234713600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((1689961268811314557869238125 : Int) * 573235202960876211487218073600 + (575792014508670070618338189757 : Int) * 10255536052971925971138510848) * (131270861478040652430572938854400 : Int) = (153487875563270272512325693454353 : Int) * 10255536052971925971138510848 * 573235202960876211487218073600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) = N3.frac (153487875563270272512325693454353) (131270861478040652430572938854400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G032082P03.g.lo = N3.frac (14268107249) (34359738368) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G032082P03.g.hi = N3.frac (228289715987) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G032082P03.l.lo = N3.frac (-120415317473) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G032082P03.l.hi = N3.frac (-60207658735) (274877906944) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G032082P03.a.lo = N3.frac (-283711095117) (274877906944) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G032082P03.a.hi = N3.frac (-567422190233) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G032082PE.getD 3 dflt).g.lo = q11EdgeS005G032082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G032082PE.getD 3 dflt).g.lo = N3.frac (14268107249) (34359738368) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G032082PE.getD 3 dflt).g.hi = q11EdgeS005G032082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G032082PE.getD 3 dflt).g.hi = N3.frac (228289715987) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G032082PE.getD 3 dflt).l.lo = q11EdgeS005G032082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G032082PE.getD 3 dflt).l.lo = N3.frac (-120415317473) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G032082PE.getD 3 dflt).l.hi = q11EdgeS005G032082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G032082PE.getD 3 dflt).l.hi = N3.frac (-60207658735) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G032082PE.getD 3 dflt).a.lo = q11EdgeS005G032082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G032082PE.getD 3 dflt).a.lo = N3.frac (-283711095117) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G032082PE.getD 3 dflt).a.hi = q11EdgeS005G032082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G032082PE.getD 3 dflt).a.hi = N3.frac (-567422190233) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-549258965844840000 : Int) * (-60207658735 : Int) * (5127768026485962985569255424 : Int) = (516712443323830432510584375 : Int) * 1193901530114459569 * 274877906944 := by decide +kernel
  have hBridge191 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) = N3.frac (516712443323830432510584375) (5127768026485962985569255424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-549258965844840000 : Int) * (-120415317473 : Int) * (10255536052971925971138510848 : Int) = (1033424886673407379045145625 : Int) * 1193901530114459569 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) = N3.frac (1033424886673407379045145625) (10255536052971925971138510848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-1113901530114459569 : Int) * (-567422190233 : Int) * (573235202960876211487218073600 : Int) = (632052445921436655825105189577 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi) = N3.frac (632052445921436655825105189577) (573235202960876211487218073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-1113901530114459569 : Int) * (-283711095117 : Int) * (286617601480438105743609036800 : Int) = (316026222961275278677609824573 : Int) * 1042708759925292200 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo) = N3.frac (316026222961275278677609824573) (286617601480438105743609036800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((516712443323830432510584375 : Int) * 573235202960876211487218073600 + (632052445921436655825105189577 : Int) * 5127768026485962985569255424) * (131270861478040652430572938854400 : Int) = (157967848665099053256220048413133 : Int) * 5127768026485962985569255424 * 573235202960876211487218073600 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) = N3.frac (157967848665099053256220048413133) (131270861478040652430572938854400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((1033424886673407379045145625 : Int) * 286617601480438105743609036800 + (316026222961275278677609824573 : Int) * 10255536052971925971138510848) * (65635430739020326215286469427200 : Int) = (78983924332841846043061581827217 : Int) * 10255536052971925971138510848 * 286617601480438105743609036800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) = N3.frac (78983924332841846043061581827217) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G032082P04.g.lo = N3.frac (238883450561) (549755813888) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G032082P04.g.hi = N3.frac (477766901125) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G032082P04.l.lo = N3.frac (-25064763351) (274877906944) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G032082P04.l.hi = N3.frac (-100259053403) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G032082P04.a.lo = N3.frac (-1212143671553) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G032082P04.a.hi = N3.frac (-1212143671551) (1099511627776) := by simp only [q11EdgeS005G032082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G032082PE.getD 4 dflt).g.lo = q11EdgeS005G032082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G032082PE.getD 4 dflt).g.lo = N3.frac (238883450561) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G032082PE.getD 4 dflt).g.hi = q11EdgeS005G032082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G032082PE.getD 4 dflt).g.hi = N3.frac (477766901125) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G032082PE.getD 4 dflt).l.lo = q11EdgeS005G032082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G032082PE.getD 4 dflt).l.lo = N3.frac (-25064763351) (274877906944) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G032082PE.getD 4 dflt).l.hi = q11EdgeS005G032082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G032082PE.getD 4 dflt).l.hi = N3.frac (-100259053403) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G032082PE.getD 4 dflt).a.lo = q11EdgeS005G032082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G032082PE.getD 4 dflt).a.lo = N3.frac (-1212143671553) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G032082PE.getD 4 dflt).a.hi = q11EdgeS005G032082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G032082PE.getD 4 dflt).a.hi = N3.frac (-1212143671551) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-549258965844840000 : Int) * (-100259053403 : Int) * (20511072105943851942277021696 : Int) = (860440374823661977687351875 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) = N3.frac (860440374823661977687351875) (20511072105943851942277021696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-549258965844840000 : Int) * (-25064763351 : Int) * (5127768026485962985569255424 : Int) = (215110093708061037257169375 : Int) * 1193901530114459569 * 274877906944 := by decide +kernel
  have hBridge244 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) = N3.frac (215110093708061037257169375) (5127768026485962985569255424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-1113901530114459569 : Int) * (-1212143671551 : Int) * (1146470405921752422974436147200 : Int) = (1350208690459217815241805021519 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi) = N3.frac (1350208690459217815241805021519) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-1113901530114459569 : Int) * (-1212143671553 : Int) * (1146470405921752422974436147200 : Int) = (1350208690461445618302033940657 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo) = N3.frac (1350208690461445618302033940657) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((860440374823661977687351875 : Int) * 1146470405921752422974436147200 + (1350208690459217815241805021519 : Int) * 20511072105943851942277021696) * (262541722956081304861145877708800 : Int) = (320211426912903753004771453927851 : Int) * 20511072105943851942277021696 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) = N3.frac (320211426912903753004771453927851) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((215110093708061037257169375 : Int) * 1146470405921752422974436147200 + (1350208690461445618302033940657 : Int) * 5127768026485962985569255424) * (262541722956081304861145877708800 : Int) = (320211426913523771698732844410453 : Int) * 5127768026485962985569255424 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) = N3.frac (320211426913523771698732844410453) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G032082P05.g.lo = N3.frac (482151637935) (1099511627776) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G032082P05.g.hi = N3.frac (241075818969) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G032082P05.l.lo = N3.frac (28158272941) (1099511627776) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G032082P05.l.hi = N3.frac (14079136471) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G032082P05.a.lo = N3.frac (-79540525491) (68719476736) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G032082P05.a.hi = N3.frac (-636324203927) (549755813888) := by simp only [q11EdgeS005G032082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G032082PE.getD 5 dflt).g.lo = q11EdgeS005G032082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G032082PE.getD 5 dflt).g.lo = N3.frac (482151637935) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G032082PE.getD 5 dflt).g.hi = q11EdgeS005G032082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G032082PE.getD 5 dflt).g.hi = N3.frac (241075818969) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G032082PE.getD 5 dflt).l.lo = q11EdgeS005G032082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G032082PE.getD 5 dflt).l.lo = N3.frac (28158272941) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G032082PE.getD 5 dflt).l.hi = q11EdgeS005G032082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G032082PE.getD 5 dflt).l.hi = N3.frac (14079136471) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G032082PE.getD 5 dflt).a.lo = q11EdgeS005G032082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G032082PE.getD 5 dflt).a.lo = N3.frac (-79540525491) (68719476736) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G032082PE.getD 5 dflt).a.hi = q11EdgeS005G032082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G032082PE.getD 5 dflt).a.hi = N3.frac (-636324203927) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-549258965844840000 : Int) * (14079136471 : Int) * (10255536052971925971138510848 : Int) = (-120829561532028596424369375 : Int) * 1193901530114459569 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) = N3.frac (-120829561532028596424369375) (10255536052971925971138510848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-549258965844840000 : Int) * (28158272941 : Int) * (20511072105943851942277021696 : Int) = (-241659123055475021507413125 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) = N3.frac (-241659123055475021507413125) (20511072105943851942277021696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-1113901530114459569 : Int) * (-636324203927 : Int) * (573235202960876211487218073600 : Int) = (708802504403150702435752527463 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi) = N3.frac (708802504403150702435752527463) (573235202960876211487218073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (71654400370109526435902259200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-1113901530114459569 : Int) * (-79540525491 : Int) * (71654400370109526435902259200 : Int) = (88600313050533075495733373379 : Int) * 1042708759925292200 * 68719476736 := by decide +kernel
  have hBridge302 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo) = N3.frac (88600313050533075495733373379) (71654400370109526435902259200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-120829561532028596424369375 : Int) * 573235202960876211487218073600 + (708802504403150702435752527463 : Int) * 10255536052971925971138510848) * (131270861478040652430572938854400 : Int) = (160769155120711544823555400789027 : Int) * 10255536052971925971138510848 * 573235202960876211487218073600 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) = N3.frac (160769155120711544823555400789027) (131270861478040652430572938854400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (71654400370109526435902259200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (16408857684755081553821617356800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-241659123055475021507413125 : Int) * 71654400370109526435902259200 + (88600313050533075495733373379 : Int) * 20511072105943851942277021696) * (16408857684755081553821617356800 : Int) = (20096144390127694271317012003791 : Int) * 20511072105943851942277021696 * 71654400370109526435902259200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) = N3.frac (20096144390127694271317012003791) (16408857684755081553821617356800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G032082P06.g.lo = N3.frac (235593857209) (549755813888) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G032082P06.g.hi = N3.frac (471187714429) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G032082P06.l.lo = N3.frac (291061972497) (2199023255552) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G032082P06.l.hi = N3.frac (145530986257) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G032082P06.a.lo = N3.frac (-1321023971979) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G032082P06.a.hi = N3.frac (-1321023971977) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G032082PE.getD 6 dflt).g.lo = q11EdgeS005G032082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G032082PE.getD 6 dflt).g.lo = N3.frac (235593857209) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G032082PE.getD 6 dflt).g.hi = q11EdgeS005G032082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G032082PE.getD 6 dflt).g.hi = N3.frac (471187714429) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G032082PE.getD 6 dflt).l.lo = q11EdgeS005G032082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G032082PE.getD 6 dflt).l.lo = N3.frac (291061972497) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G032082PE.getD 6 dflt).l.hi = q11EdgeS005G032082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G032082PE.getD 6 dflt).l.hi = N3.frac (145530986257) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G032082PE.getD 6 dflt).a.lo = q11EdgeS005G032082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G032082PE.getD 6 dflt).a.lo = N3.frac (-1321023971979) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G032082PE.getD 6 dflt).a.hi = q11EdgeS005G032082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G032082PE.getD 6 dflt).a.hi = N3.frac (-1321023971977) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-549258965844840000 : Int) * (145530986257 : Int) * (20511072105943851942277021696 : Int) = (-1248971859529678788036935625 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) = N3.frac (-1248971859529678788036935625) (20511072105943851942277021696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-549258965844840000 : Int) * (291061972497 : Int) * (41022144211887703884554043392 : Int) = (-2497943718913460663271335625 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) = N3.frac (-2497943718913460663271335625) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-1113901530114459569 : Int) * (-1321023971977 : Int) * (1146470405921752422974436147200 : Int) = (1471490623703061259281155497913 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi) = N3.frac (1471490623703061259281155497913) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-1113901530114459569 : Int) * (-1321023971979 : Int) * (1146470405921752422974436147200 : Int) = (1471490623705289062341384417051 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo) = N3.frac (1471490623705289062341384417051) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-1248971859529678788036935625 : Int) * 1146470405921752422974436147200 + (1471490623703061259281155497913 : Int) * 20511072105943851942277021696) * (262541722956081304861145877708800 : Int) = (320984513026021139888511833022077 : Int) * 20511072105943851942277021696 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) = N3.frac (320984513026021139888511833022077) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-2497943718913460663271335625 : Int) * 1146470405921752422974436147200 + (1471490623705289062341384417051 : Int) * 41022144211887703884554043392) * (20195517150467792681626605977600 : Int) = (24691116386728080540864652577283 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) = N3.frac (24691116386728080540864652577283) (20195517150467792681626605977600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G032082P07.g.lo = N3.frac (446175234921) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G032082P07.g.hi = N3.frac (223087617463) (549755813888) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G032082P07.l.lo = N3.frac (506297448475) (2199023255552) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G032082P07.l.hi = N3.frac (15821795265) (68719476736) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G032082P07.a.lo = N3.frac (-1360443399345) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G032082P07.a.hi = N3.frac (-1360443399343) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G032082PE.getD 7 dflt).g.lo = q11EdgeS005G032082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G032082PE.getD 7 dflt).g.lo = N3.frac (446175234921) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G032082PE.getD 7 dflt).g.hi = q11EdgeS005G032082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G032082PE.getD 7 dflt).g.hi = N3.frac (223087617463) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G032082PE.getD 7 dflt).l.lo = q11EdgeS005G032082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G032082PE.getD 7 dflt).l.lo = N3.frac (506297448475) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G032082PE.getD 7 dflt).l.hi = q11EdgeS005G032082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G032082PE.getD 7 dflt).l.hi = N3.frac (15821795265) (68719476736) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G032082PE.getD 7 dflt).a.lo = q11EdgeS005G032082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G032082PE.getD 7 dflt).a.lo = N3.frac (-1360443399345) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G032082PE.getD 7 dflt).a.hi = q11EdgeS005G032082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G032082PE.getD 7 dflt).a.hi = N3.frac (-1360443399343) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-549258965844840000 : Int) * (15821795265 : Int) * (1281942006621490746392313856 : Int) = (-135785357891604472448165625 : Int) * 1193901530114459569 * 68719476736 := by decide +kernel
  have hBridge383 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) = N3.frac (-135785357891604472448165625) (1281942006621490746392313856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (3155549554760592606504157184 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-549258965844840000 : Int) * (506297448475 : Int) * (3155549554760592606504157184 : Int) = (-334240880960648635510359375 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) = N3.frac (-334240880960648635510359375) (3155549554760592606504157184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-1113901530114459569 : Int) * (-1360443399343 : Int) * (1146470405921752422974436147200 : Int) = (1515399984162284459927694663167 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi) = N3.frac (1515399984162284459927694663167) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (229294081184350484594887229440 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-1113901530114459569 : Int) * (-1360443399345 : Int) * (229294081184350484594887229440 : Int) = (303079996832902452597584716461 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo) = N3.frac (303079996832902452597584716461) (229294081184350484594887229440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-135785357891604472448165625 : Int) * 1146470405921752422974436147200 + (1515399984162284459927694663167 : Int) * 1281942006621490746392313856) * (262541722956081304861145877708800 : Int) = (319217755076962545366057757865243 : Int) * 1281942006621490746392313856 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) = N3.frac (319217755076962545366057757865243) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (3155549554760592606504157184 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (229294081184350484594887229440 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-334240880960648635510359375 : Int) * 229294081184350484594887229440 + (303079996832902452597584716461 : Int) * 3155549554760592606504157184) * (52508344591216260972229175541760 : Int) = (63843551015549468349954520069569 : Int) * 3155549554760592606504157184 * 229294081184350484594887229440 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) = N3.frac (63843551015549468349954520069569) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G032082P08.g.lo = N3.frac (408255728465) (1099511627776) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G032082P08.g.hi = N3.frac (102063932117) (274877906944) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G032082P08.l.lo = N3.frac (704473697987) (2199023255552) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G032082P08.l.hi = N3.frac (704473697989) (2199023255552) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G032082P08.a.lo = N3.frac (-696552395983) (549755813888) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G032082P08.a.hi = N3.frac (-348276197991) (274877906944) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G032082PE.getD 8 dflt).g.lo = q11EdgeS005G032082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G032082PE.getD 8 dflt).g.lo = N3.frac (408255728465) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G032082PE.getD 8 dflt).g.hi = q11EdgeS005G032082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G032082PE.getD 8 dflt).g.hi = N3.frac (102063932117) (274877906944) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G032082PE.getD 8 dflt).l.lo = q11EdgeS005G032082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G032082PE.getD 8 dflt).l.lo = N3.frac (704473697987) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G032082PE.getD 8 dflt).l.hi = q11EdgeS005G032082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G032082PE.getD 8 dflt).l.hi = N3.frac (704473697989) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G032082PE.getD 8 dflt).a.lo = q11EdgeS005G032082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G032082PE.getD 8 dflt).a.lo = N3.frac (-696552395983) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G032082PE.getD 8 dflt).a.hi = q11EdgeS005G032082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G032082PE.getD 8 dflt).a.hi = N3.frac (-348276197991) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-549258965844840000 : Int) * (704473697989 : Int) * (41022144211887703884554043392 : Int) = (-6045913981598879381156668125 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) = N3.frac (-6045913981598879381156668125) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-549258965844840000 : Int) * (704473697987 : Int) * (41022144211887703884554043392 : Int) = (-6045913981581715038474016875 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) = N3.frac (-6045913981581715038474016875) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-1113901530114459569 : Int) * (-348276197991 : Int) * (286617601480438105743609036800 : Int) = (387945389844621369745008525879 : Int) * 1042708759925292200 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi) = N3.frac (387945389844621369745008525879) (286617601480438105743609036800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-1113901530114459569 : Int) * (-696552395983 : Int) * (573235202960876211487218073600 : Int) = (775890779690356641020131511327 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo) = N3.frac (775890779690356641020131511327) (573235202960876211487218073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-6045913981598879381156668125 : Int) * 286617601480438105743609036800 + (387945389844621369745008525879 : Int) * 41022144211887703884554043392) * (65635430739020326215286469427200 : Int) = (79166031903860086661756283426291 : Int) * 41022144211887703884554043392 * 286617601480438105743609036800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi)) = N3.frac (79166031903860086661756283426291) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-6045913981581715038474016875 : Int) * 573235202960876211487218073600 + (775890779690356641020131511327 : Int) * 41022144211887703884554043392) * (131270861478040652430572938854400 : Int) = (158332063808030182670493262093883 : Int) * 41022144211887703884554043392 * 573235202960876211487218073600 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo)) = N3.frac (158332063808030182670493262093883) (131270861478040652430572938854400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G032082F00.g.lo = N3.frac (-355397492011) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G032082F00.g.hi = N3.frac (-355397491949) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G032082F00.l.lo = N3.frac (-1125056339619) (2199023255552) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G032082F00.l.hi = N3.frac (-562528169673) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G032082F00.a.lo = N3.frac (446935933693) (549755813888) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G032082F00.a.hi = N3.frac (223467966847) (274877906944) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G032082FE.getD 0 dflt).g.lo = q11EdgeS005G032082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G032082FE.getD 0 dflt).g.lo = N3.frac (-355397492011) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G032082FE.getD 0 dflt).g.hi = q11EdgeS005G032082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G032082FE.getD 0 dflt).g.hi = N3.frac (-355397491949) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G032082FE.getD 0 dflt).l.lo = q11EdgeS005G032082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G032082FE.getD 0 dflt).l.lo = N3.frac (-1125056339619) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G032082FE.getD 0 dflt).l.hi = q11EdgeS005G032082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G032082FE.getD 0 dflt).l.hi = N3.frac (-562528169673) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G032082FE.getD 0 dflt).a.lo = q11EdgeS005G032082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G032082FE.getD 0 dflt).a.lo = N3.frac (446935933693) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G032082FE.getD 0 dflt).a.hi = q11EdgeS005G032082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G032082FE.getD 0 dflt).a.hi = N3.frac (223467966847) (274877906944) := hBridge473.trans hBridge462
  have hInt475 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-549258965844840000 : Int) * (-562528169673 : Int) * (20511072105943851942277021696 : Int) = (4827713136455979176742770625 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) = N3.frac (4827713136455979176742770625) (20511072105943851942277021696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-549258965844840000 : Int) * (-1125056339619 : Int) * (41022144211887703884554043392 : Int) = (9655426275254891129667436875 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) = N3.frac (9655426275254891129667436875) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-1113901530114459569 : Int) * (223467966847 : Int) * (286617601480438105743609036800 : Int) = (-248921310202440623080613908943 : Int) * 1042708759925292200 * 274877906944 := by decide +kernel
  have hBridge489 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi) = N3.frac (-248921310202440623080613908943) (286617601480438105743609036800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-1113901530114459569 : Int) * (446935933693 : Int) * (573235202960876211487218073600 : Int) = (-497842620403767344631113358317 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo) = N3.frac (-497842620403767344631113358317) (573235202960876211487218073600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (20511072105943851942277021696 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((4827713136455979176742770625 : Int) * 286617601480438105743609036800 + (-248921310202440623080613908943 : Int) * 20511072105943851942277021696) * (65635430739020326215286469427200 : Int) = (-41554297999699769319883719147947 : Int) * 20511072105943851942277021696 * 286617601480438105743609036800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) = N3.frac (-41554297999699769319883719147947) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (573235202960876211487218073600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (10097758575233896340813302988800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((9655426275254891129667436875 : Int) * 573235202960876211487218073600 + (-497842620403767344631113358317 : Int) * 41022144211887703884554043392) * (10097758575233896340813302988800 : Int) = (-6392968922434390023506858542661 : Int) * 41022144211887703884554043392 * 573235202960876211487218073600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) = N3.frac (-6392968922434390023506858542661) (10097758575233896340813302988800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G032082F01.g.lo = N3.frac (-360235319347) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G032082F01.g.hi = N3.frac (-22514707459) (68719476736) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G032082F01.l.lo = N3.frac (440989268447) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G032082F01.l.hi = N3.frac (13780914639) (34359738368) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G032082F01.a.lo = N3.frac (1419734893775) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G032082F01.a.hi = N3.frac (1419734893777) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G032082FE.getD 1 dflt).g.lo = q11EdgeS005G032082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G032082FE.getD 1 dflt).g.lo = N3.frac (-360235319347) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G032082FE.getD 1 dflt).g.hi = q11EdgeS005G032082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G032082FE.getD 1 dflt).g.hi = N3.frac (-22514707459) (68719476736) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G032082FE.getD 1 dflt).l.lo = q11EdgeS005G032082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G032082FE.getD 1 dflt).l.lo = N3.frac (440989268447) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G032082FE.getD 1 dflt).l.hi = q11EdgeS005G032082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G032082FE.getD 1 dflt).l.hi = N3.frac (13780914639) (34359738368) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G032082FE.getD 1 dflt).a.lo = q11EdgeS005G032082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G032082FE.getD 1 dflt).a.lo = N3.frac (1419734893775) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G032082FE.getD 1 dflt).a.hi = q11EdgeS005G032082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G032082FE.getD 1 dflt).a.hi = N3.frac (1419734893777) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (640971003310745373196156928 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-549258965844840000 : Int) * (13780914639 : Int) * (640971003310745373196156928 : Int) = (-118270170672080571228324375 : Int) * 1193901530114459569 * 34359738368 := by decide +kernel
  have hBridge527 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) = N3.frac (-118270170672080571228324375) (640971003310745373196156928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (1577774777380296303252078592 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-549258965844840000 : Int) * (440989268447 : Int) * (1577774777380296303252078592 : Int) = (-291126573961384315997311875 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) = N3.frac (-291126573961384315997311875) (1577774777380296303252078592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-1113901530114459569 : Int) * (1419734893777 : Int) * (1146470405921752422974436147200 : Int) = (-1581444870535090022845976202113 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi) = N3.frac (-1581444870535090022845976202113) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (45858816236870096918977445888 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-1113901530114459569 : Int) * (1419734893775 : Int) * (45858816236870096918977445888 : Int) = (-63257794821314488791429891319 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo) = N3.frac (-63257794821314488791429891319) (45858816236870096918977445888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (640971003310745373196156928 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-118270170672080571228324375 : Int) * 1146470405921752422974436147200 + (-1581444870535090022845976202113 : Int) * 640971003310745373196156928) * (262541722956081304861145877708800 : Int) = (-410594337259819817206850214283877 : Int) * 640971003310745373196156928 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) = N3.frac (-410594337259819817206850214283877) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (1577774777380296303252078592 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (45858816236870096918977445888 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (10501668918243252194445835108352 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-291126573961384315997311875 : Int) * 45858816236870096918977445888 + (-63257794821314488791429891319 : Int) * 1577774777380296303252078592) * (10501668918243252194445835108352 : Int) = (-16423773490367991940515552952051 : Int) * 1577774777380296303252078592 * 45858816236870096918977445888 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) = N3.frac (-16423773490367991940515552952051) (10501668918243252194445835108352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G032082F02.g.lo = N3.frac (189677577101) (549755813888) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G032082F02.g.hi = N3.frac (379355154233) (1099511627776) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G032082F02.l.lo = N3.frac (248557529365) (274877906944) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G032082F02.l.hi = N3.frac (31069691171) (34359738368) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G032082F02.a.lo = N3.frac (771408281935) (549755813888) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G032082F02.a.hi = N3.frac (48213017621) (34359738368) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G032082FE.getD 2 dflt).g.lo = q11EdgeS005G032082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G032082FE.getD 2 dflt).g.lo = N3.frac (189677577101) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G032082FE.getD 2 dflt).g.hi = q11EdgeS005G032082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G032082FE.getD 2 dflt).g.hi = N3.frac (379355154233) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G032082FE.getD 2 dflt).l.lo = q11EdgeS005G032082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G032082FE.getD 2 dflt).l.lo = N3.frac (248557529365) (274877906944) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G032082FE.getD 2 dflt).l.hi = q11EdgeS005G032082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G032082FE.getD 2 dflt).l.hi = N3.frac (31069691171) (34359738368) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G032082FE.getD 2 dflt).a.lo = q11EdgeS005G032082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G032082FE.getD 2 dflt).a.lo = N3.frac (771408281935) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G032082FE.getD 2 dflt).a.hi = q11EdgeS005G032082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G032082FE.getD 2 dflt).a.hi = N3.frac (48213017621) (34359738368) := hBridge569.trans hBridge558
  have hInt571 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (640971003310745373196156928 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-549258965844840000 : Int) * (31069691171 : Int) * (640971003310745373196156928 : Int) = (-266645413151593998498556875 : Int) * 1193901530114459569 * 34359738368 := by decide +kernel
  have hBridge575 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) = N3.frac (-266645413151593998498556875) (640971003310745373196156928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-549258965844840000 : Int) * (248557529365 : Int) * (5127768026485962985569255424 : Int) = (-2133163305187005473964478125 : Int) * 1193901530114459569 * 274877906944 := by decide +kernel
  have hBridge580 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) = N3.frac (-2133163305187005473964478125) (5127768026485962985569255424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (5039696185828493911654400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-1113901530114459569 : Int) * (48213017621 : Int) * (5039696185828493911654400 : Int) = (-7554445646288831248711361 : Int) * 1042708759925292200 * 34359738368 := by decide +kernel
  have hBridge585 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi) = N3.frac (-7554445646288831248711361) (5039696185828493911654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (114647040592175242297443614720 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-1113901530114459569 : Int) * (771408281935 : Int) * (114647040592175242297443614720 : Int) = (-171854573118072584004662117203 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo) = N3.frac (-171854573118072584004662117203) (114647040592175242297443614720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (640971003310745373196156928 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (5039696185828493911654400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (631109910952118521300831436800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-266645413151593998498556875 : Int) * 5039696185828493911654400 + (-7554445646288831248711361 : Int) * 640971003310745373196156928) * (631109910952118521300831436800 : Int) = (-1208569552086031937635763381917 : Int) * 640971003310745373196156928 * 5039696185828493911654400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) = N3.frac (-1208569552086031937635763381917) (631109910952118521300831436800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (114647040592175242297443614720 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (2019551715046779268162660597760 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-2133163305187005473964478125 : Int) * 114647040592175242297443614720 + (-171854573118072584004662117203 : Int) * 5127768026485962985569255424) * (2019551715046779268162660597760 : Int) = (-3867422566661237674135827141499 : Int) * 5127768026485962985569255424 * 114647040592175242297443614720 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) = N3.frac (-3867422566661237674135827141499) (2019551715046779268162660597760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G032082F03.g.lo = N3.frac (392263997073) (274877906944) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G032082F03.g.hi = N3.frac (1569055988387) (1099511627776) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G032082F03.l.lo = N3.frac (2729630193859) (2199023255552) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G032082F03.l.hi = N3.frac (2729630193913) (2199023255552) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G032082F03.a.lo = N3.frac (199481311273) (137438953472) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G032082F03.a.hi = N3.frac (1595850490187) (1099511627776) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G032082FE.getD 3 dflt).g.lo = q11EdgeS005G032082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G032082FE.getD 3 dflt).g.lo = N3.frac (392263997073) (274877906944) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G032082FE.getD 3 dflt).g.hi = q11EdgeS005G032082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G032082FE.getD 3 dflt).g.hi = N3.frac (1569055988387) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G032082FE.getD 3 dflt).l.lo = q11EdgeS005G032082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G032082FE.getD 3 dflt).l.lo = N3.frac (2729630193859) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G032082FE.getD 3 dflt).l.hi = q11EdgeS005G032082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G032082FE.getD 3 dflt).l.hi = N3.frac (2729630193913) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G032082FE.getD 3 dflt).a.lo = q11EdgeS005G032082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G032082FE.getD 3 dflt).a.lo = N3.frac (199481311273) (137438953472) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G032082FE.getD 3 dflt).a.hi = q11EdgeS005G032082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G032082FE.getD 3 dflt).a.hi = N3.frac (1595850490187) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-549258965844840000 : Int) * (2729630193913 : Int) * (41022144211887703884554043392 : Int) = (-23426154022617257079225920625 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) = N3.frac (-23426154022617257079225920625) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-549258965844840000 : Int) * (2729630193859 : Int) * (41022144211887703884554043392 : Int) = (-23426154022153819826794336875 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) = N3.frac (-23426154022153819826794336875) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-1113901530114459569 : Int) * (1595850490187 : Int) * (1146470405921752422974436147200 : Int) = (-1777620302853209645405242749403 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi) = N3.frac (-1777620302853209645405242749403) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (143308800740219052871804518400 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-1113901530114459569 : Int) * (199481311273 : Int) * (143308800740219052871804518400 : Int) = (-222202537856233492601862421337 : Int) * 1042708759925292200 * 137438953472 := by decide +kernel
  have hBridge638 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo) = N3.frac (-222202537856233492601862421337) (143308800740219052871804518400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-23426154022617257079225920625 : Int) * 1146470405921752422974436147200 + (-1777620302853209645405242749403 : Int) * 41022144211887703884554043392) * (262541722956081304861145877708800 : Int) = (-557002435098135454104846481613287 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) = N3.frac (-557002435098135454104846481613287) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (143308800740219052871804518400 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-23426154022153819826794336875 : Int) * 143308800740219052871804518400 + (-222202537856233492601862421337 : Int) * 41022144211887703884554043392) * (32817715369510163107643234713600 : Int) = (-69625304386800525667261963986173 : Int) * 41022144211887703884554043392 * 143308800740219052871804518400 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) = N3.frac (-69625304386800525667261963986173) (32817715369510163107643234713600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G032082F04.g.lo = N3.frac (3078535557391) (1099511627776) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G032082F04.g.hi = N3.frac (3078535557399) (1099511627776) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G032082F04.l.lo = N3.frac (3285181321429) (2199023255552) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G032082F04.l.hi = N3.frac (410647665179) (274877906944) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G032082F04.a.lo = N3.frac (812625069485) (549755813888) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G032082F04.a.hi = N3.frac (406312534743) (274877906944) := by simp only [q11EdgeS005G032082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G032082FE.getD 4 dflt).g.lo = q11EdgeS005G032082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G032082FE.getD 4 dflt).g.lo = N3.frac (3078535557391) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G032082FE.getD 4 dflt).g.hi = q11EdgeS005G032082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G032082FE.getD 4 dflt).g.hi = N3.frac (3078535557399) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G032082FE.getD 4 dflt).l.lo = q11EdgeS005G032082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G032082FE.getD 4 dflt).l.lo = N3.frac (3285181321429) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G032082FE.getD 4 dflt).l.hi = q11EdgeS005G032082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G032082FE.getD 4 dflt).l.hi = N3.frac (410647665179) (274877906944) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G032082FE.getD 4 dflt).a.lo = q11EdgeS005G032082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G032082FE.getD 4 dflt).a.lo = N3.frac (812625069485) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G032082FE.getD 4 dflt).a.hi = q11EdgeS005G032082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G032082FE.getD 4 dflt).a.hi = N3.frac (406312534743) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-549258965844840000 : Int) * (410647665179 : Int) * (5127768026485962985569255424 : Int) = (-3524248623481494581012911875 : Int) * 1193901530114459569 * 274877906944 := by decide +kernel
  have hBridge671 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) = N3.frac (-3524248623481494581012911875) (5127768026485962985569255424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-549258965844840000 : Int) * (3285181321429 : Int) * (41022144211887703884554043392 : Int) = (-28193988987826210134079318125 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) = N3.frac (-28193988987826210134079318125) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-1113901530114459569 : Int) * (406312534743 : Int) * (286617601480438105743609036800 : Int) = (-452592154154912214395981305767 : Int) * 1042708759925292200 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi) = N3.frac (-452592154154912214395981305767) (286617601480438105743609036800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (114647040592175242297443614720 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-1113901530114459569 : Int) * (812625069485 : Int) * (114647040592175242297443614720 : Int) = (-181036861661742105452369630393 : Int) * 1042708759925292200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo) = N3.frac (-181036861661742105452369630393) (114647040592175242297443614720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (5127768026485962985569255424 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (286617601480438105743609036800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-3524248623481494581012911875 : Int) * 286617601480438105743609036800 + (-452592154154912214395981305767 : Int) * 5127768026485962985569255424) * (65635430739020326215286469427200 : Int) = (-148753985682038027733644991020643 : Int) * 5127768026485962985569255424 * 286617601480438105743609036800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) = N3.frac (-148753985682038027733644991020643) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (114647040592175242297443614720 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (26254172295608130486114587770880 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-28193988987826210134079318125 : Int) * 114647040592175242297443614720 + (-181036861661742105452369630393 : Int) * 41022144211887703884554043392) * (26254172295608130486114587770880 : Int) = (-59501594272747716634403408959997 : Int) * 41022144211887703884554043392 * 114647040592175242297443614720 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) = N3.frac (-59501594272747716634403408959997) (26254172295608130486114587770880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G032082E0.g.lo = N3.frac (62627458309) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G032082E0.g.hi = N3.frac (15656864585) (274877906944) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G032082E0.l.lo = N3.frac (-480717234183) (549755813888) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G032082E0.l.hi = N3.frac (-1922868935829) (2199023255552) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G032082E0.a.lo = N3.frac (-170830201961) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G032082E0.a.hi = N3.frac (-170830201959) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-549258965844840000 : Int) * (-1922868935829 : Int) * (41022144211887703884554043392 : Int) = (16502390674196946073918318125 : Int) * 1193901530114459569 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) = N3.frac (16502390674196946073918318125) (41022144211887703884554043392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-549258965844840000 : Int) * (-480717234183 : Int) * (10255536052971925971138510848 : Int) = (4125597670486661698783839375 : Int) * 1193901530114459569 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) = N3.frac (4125597670486661698783839375) (10255536052971925971138510848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-1113901530114459569 : Int) * (-170830201959 : Int) * (1146470405921752422974436147200 : Int) = (190288023351892248558410095671 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi) = N3.frac (190288023351892248558410095671) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-1113901530114459569 : Int) * (-170830201961 : Int) * (1146470405921752422974436147200 : Int) = (190288023354120051618639014809 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo) = N3.frac (190288023354120051618639014809) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (41022144211887703884554043392 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((16502390674196946073918318125 : Int) * 1146470405921752422974436147200 + (190288023351892248558410095671 : Int) * 41022144211887703884554043392) * (262541722956081304861145877708800 : Int) = (149191257662443779792953147908659 : Int) * 41022144211887703884554043392 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) = N3.frac (149191257662443779792953147908659) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((4125597670486661698783839375 : Int) * 1146470405921752422974436147200 + (190288023354120051618639014809 : Int) * 10255536052971925971138510848) * (262541722956081304861145877708800 : Int) = (149191257712552031309534622391261 : Int) * 10255536052971925971138510848 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) = N3.frac (149191257712552031309534622391261) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G032082E2.g.lo = N3.frac (-10583032009) (274877906944) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G032082E2.g.hi = N3.frac (-1322879001) (34359738368) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G032082E2.l.lo = N3.frac (818523638621) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G032082E2.l.hi = N3.frac (409261819311) (549755813888) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G032082E2.a.lo = N3.frac (-1510494726765) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G032082E2.a.hi = N3.frac (-1510494726763) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-549258965844840000 : Int) * (409261819311 : Int) * (10255536052971925971138510848 : Int) = (-3512355056789650445964144375 : Int) * 1193901530114459569 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) = N3.frac (-3512355056789650445964144375) (10255536052971925971138510848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (1577774777380296303252078592 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-549258965844840000 : Int) * (818523638621 : Int) * (1577774777380296303252078592 : Int) = (-540362316428516824660535625 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) = N3.frac (-540362316428516824660535625) (1577774777380296303252078592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-1113901530114459569 : Int) * (-1510494726763 : Int) * (1146470405921752422974436147200 : Int) = (1682542387371128222792065745147 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi) = N3.frac (1682542387371128222792065745147) (1146470405921752422974436147200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1042708759925292200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (229294081184350484594887229440 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-1113901530114459569 : Int) * (-1510494726765 : Int) * (229294081184350484594887229440 : Int) = (336508477474671205170458932857 : Int) * 1042708759925292200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo) = N3.frac (336508477474671205170458932857) (229294081184350484594887229440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (10255536052971925971138510848 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (1146470405921752422974436147200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-3512355056789650445964144375 : Int) * 1146470405921752422974436147200 + (1682542387371128222792065745147 : Int) * 10255536052971925971138510848) * (262541722956081304861145877708800 : Int) = (295385917254173311602700959638663 : Int) * 10255536052971925971138510848 * 1146470405921752422974436147200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)) = N3.frac (295385917254173311602700959638663) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (1577774777380296303252078592 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (229294081184350484594887229440 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-540362316428516824660535625 : Int) * 229294081184350484594887229440 + (336508477474671205170458932857 : Int) * 1577774777380296303252078592) * (52508344591216260972229175541760 : Int) = (59077183450958666059332470024253 : Int) * 1577774777380296303252078592 * 229294081184350484594887229440 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)) = N3.frac (59077183450958666059332470024253) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (16408857684755081553821617356800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((262208370140824804016127644041659 : Int) * 262541722956081304861145877708800 - (290516857876592244595786279262347 : Int) * 262541722956081304861145877708800) * (16408857684755081553821617356800 : Int) = (-1769280483485465036228664701293 : Int) * 262541722956081304861145877708800 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))) = N3.frac (-1769280483485465036228664701293) (16408857684755081553821617356800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (5048879287616948170406651494400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((262208370141444822710089034524261 : Int) * 52508344591216260972229175541760 - (58103371573173172186055966555949 : Int) * 262541722956081304861145877708800) * (5048879287616948170406651494400 : Int) = (-544393994700404581157515351067 : Int) * 262541722956081304861145877708800 * 52508344591216260972229175541760 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))) = N3.frac (-544393994700404581157515351067) (5048879287616948170406651494400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (16408857684755081553821617356800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-1769280483485465036228664701293 : Int) * (1538330407945788895670776627200000000000000 : Int) = (-12384963384398255253600652909051 : Int) * 93750000000 * 16408857684755081553821617356800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)))) = N3.frac (-12384963384398255253600652909051) (1538330407945788895670776627200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (5048879287616948170406651494400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-544393994700404581157515351067 : Int) * (473332433214088890975623577600000000000000 : Int) = (-3810757962902832068102607457469 : Int) * 93750000000 * 5048879287616948170406651494400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)))) = N3.frac (-3810757962902832068102607457469) (473332433214088890975623577600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 1538330407945788895670776627200000000000000 + (-12384963384398255253600652909051 : Int) * 1) * (1538330407945788895670776627200000000000000 : Int) = (-12384963384398255253600652909051 : Int) * 1 * 1538330407945788895670776627200000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) = N3.frac (-12384963384398255253600652909051) (1538330407945788895670776627200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 473332433214088890975623577600000000000000 + (-3810757962902832068102607457469 : Int) * 1) * (473332433214088890975623577600000000000000 : Int) = (-3810757962902832068102607457469 : Int) * 1 * 473332433214088890975623577600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) = N3.frac (-3810757962902832068102607457469) (473332433214088890975623577600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((58103371573173172186055966555949 : Int) * 131270861478040652430572938854400 - (153487875563270272512325693454353 : Int) * 52508344591216260972229175541760) * (262541722956081304861145877708800 : Int) = (-16458893260674684094371554128961 : Int) * 52508344591216260972229175541760 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))) = N3.frac (-16458893260674684094371554128961) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((290516857876592244595786279262347 : Int) * 32817715369510163107643234713600 - (38371968890740065791336249553263 : Int) * 262541722956081304861145877708800) * (20195517150467792681626605977600 : Int) = (-1266068711486790902684901320289 : Int) * 262541722956081304861145877708800 * 32817715369510163107643234713600 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))) = N3.frac (-1266068711486790902684901320289) (20195517150467792681626605977600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-16458893260674684094371554128961 : Int) * (1 : Int) = (0 : Int) * 1 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1266068711486790902684901320289 : Int) * (1 : Int) = (0 : Int) * 1 * 20195517150467792681626605977600 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-12384963384398255253600652909051 : Int) * 1 + (0 : Int) * 1538330407945788895670776627200000000000000) * (1538330407945788895670776627200000000000000 : Int) = (-12384963384398255253600652909051 : Int) * 1538330407945788895670776627200000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) = N3.frac (-12384963384398255253600652909051) (1538330407945788895670776627200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-3810757962902832068102607457469 : Int) * 1 + (0 : Int) * 473332433214088890975623577600000000000000) * (473332433214088890975623577600000000000000 : Int) = (-3810757962902832068102607457469 : Int) * 473332433214088890975623577600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) = N3.frac (-3810757962902832068102607457469) (473332433214088890975623577600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((38371968890740065791336249553263 : Int) * 65635430739020326215286469427200 - (78983924332841846043061581827217 : Int) * 32817715369510163107643234713600) * (65635430739020326215286469427200 : Int) = (-2239986551361714460389082720691 : Int) * 32817715369510163107643234713600 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))) = N3.frac (-2239986551361714460389082720691) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (6563543073902032621528646942720 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((153487875563270272512325693454353 : Int) * 131270861478040652430572938854400 - (157967848665099053256220048413133 : Int) * 131270861478040652430572938854400) * (6563543073902032621528646942720 : Int) = (-223998655091439037194717747939 : Int) * 131270861478040652430572938854400 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))) = N3.frac (-223998655091439037194717747939) (6563543073902032621528646942720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (984531461085304893229297041408000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-2239986551361714460389082720691 : Int) * (984531461085304893229297041408000000000000 : Int) = (-9650100068557307731602728081943149580823 : Int) * 15000000000 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)))) = N3.frac (-9650100068557307731602728081943149580823) (984531461085304893229297041408000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (6563543073902032621528646942720 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (32817715369510163107643234713600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-223998655091439037194717747939 : Int) * (32817715369510163107643234713600000000000 : Int) = (-321670002221006267635621036155361254189 : Int) * 15000000000 * 6563543073902032621528646942720 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)))) = N3.frac (-321670002221006267635621036155361254189) (32817715369510163107643234713600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (1538330407945788895670776627200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (984531461085304893229297041408000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (24613286527132622330732426035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-12384963384398255253600652909051 : Int) * 984531461085304893229297041408000000000000 + (-9650100068557307731602728081943149580823 : Int) * 1538330407945788895670776627200000000000000) * (24613286527132622330732426035200000000000000 : Int) = (-241252501912092107440440286106189186065391 : Int) * 1538330407945788895670776627200000000000000 * 984531461085304893229297041408000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) = N3.frac (-241252501912092107440440286106189186065391) (24613286527132622330732426035200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (473332433214088890975623577600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (32817715369510163107643234713600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (53740800277582144826926694400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-3810757962902832068102607457469 : Int) * 32817715369510163107643234713600000000000 + (-321670002221006267635621036155361254189 : Int) * 473332433214088890975623577600000000000000) * (53740800277582144826926694400000000000000 : Int) = (-526752187475795010475246822397066655961 : Int) * 473332433214088890975623577600000000000000 * 32817715369510163107643234713600000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) = N3.frac (-526752187475795010475246822397066655961) (53740800277582144826926694400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((157967848665099053256220048413133 : Int) * 262541722956081304861145877708800 - (320211426913523771698732844410453 : Int) * 131270861478040652430572938854400) * (20195517150467792681626605977600 : Int) = (-328902275640435783560980583399 : Int) * 131270861478040652430572938854400 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))) = N3.frac (-328902275640435783560980583399) (20195517150467792681626605977600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((78983924332841846043061581827217 : Int) * 262541722956081304861145877708800 - (320211426912903753004771453927851 : Int) * 65635430739020326215286469427200) * (262541722956081304861145877708800 : Int) = (-4275729581536368832525126618983 : Int) * 65635430739020326215286469427200 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))) = N3.frac (-4275729581536368832525126618983) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (7573318931425422255609977241600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-328902275640435783560980583399 : Int) * (7573318931425422255609977241600000000000000 : Int) = (-68062752265650380246511287623162565084071 : Int) * 375000000000 * 20195517150467792681626605977600 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)))) = N3.frac (-68062752265650380246511287623162565084071) (7573318931425422255609977241600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-4275729581536368832525126618983 : Int) * (32817715369510163107643234713600000000000000 : Int) = (-294938593027726501446693282726160654054669 : Int) * 375000000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)))) = N3.frac (-294938593027726501446693282726160654054669) (32817715369510163107643234713600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (24613286527132622330732426035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (7573318931425422255609977241600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-241252501912092107440440286106189186065391 : Int) * 7573318931425422255609977241600000000000000 + (-68062752265650380246511287623162565084071 : Int) * 24613286527132622330732426035200000000000000) * (32817715369510163107643234713600000000000000 : Int) = (-616608595700607790988802627841956696784829 : Int) * 24613286527132622330732426035200000000000000 * 7573318931425422255609977241600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) = N3.frac (-616608595700607790988802627841956696784829) (32817715369510163107643234713600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (53740800277582144826926694400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-526752187475795010475246822397066655961 : Int) * 32817715369510163107643234713600000000000000 + (-294938593027726501446693282726160654054669 : Int) * 53740800277582144826926694400000000000000) * (98453146108530489322929704140800000000000000 : Int) = (-1849825786538835963530732026809908075884559 : Int) * 53740800277582144826926694400000000000000 * 32817715369510163107643234713600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) = N3.frac (-1849825786538835963530732026809908075884559) (98453146108530489322929704140800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (16408857684755081553821617356800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((320211426912903753004771453927851 : Int) * 16408857684755081553821617356800 - (20096144390127694271317012003791 : Int) * 262541722956081304861145877708800) * (52508344591216260972229175541760 : Int) = (-265376665827871067260147626561 : Int) * 262541722956081304861145877708800 * 16408857684755081553821617356800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))) = N3.frac (-265376665827871067260147626561) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((320211426913523771698732844410453 : Int) * 131270861478040652430572938854400 - (160769155120711544823555400789027 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-1326883327899317948377957167601 : Int) * 262541722956081304861145877708800 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))) = N3.frac (-1326883327899317948377957167601) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (131270861478040652430572938854400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-265376665827871067260147626561 : Int) * (131270861478040652430572938854400000000000 : Int) = (-461497438002512123040952018921768331519 : Int) * 7500000000 * 52508344591216260972229175541760 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)))) = N3.frac (-461497438002512123040952018921768331519) (131270861478040652430572938854400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (1969062922170609786458594082816000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1326883327899317948377957167601 : Int) * (1969062922170609786458594082816000000000000 : Int) = (-6922461563568302831806640706169477165037 : Int) * 7500000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)))) = N3.frac (-6922461563568302831806640706169477165037) (1969062922170609786458594082816000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (131270861478040652430572938854400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-616608595700607790988802627841956696784829 : Int) * 131270861478040652430572938854400000000000 + (-461497438002512123040952018921768331519 : Int) * 32817715369510163107643234713600000000000000) * (2524439643808474085203325747200000000000000 : Int) = (-56306381169325832442233894813261444589583 : Int) * 32817715369510163107643234713600000000000000 * 131270861478040652430572938854400000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) = N3.frac (-56306381169325832442233894813261444589583) (2524439643808474085203325747200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (1969062922170609786458594082816000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-1849825786538835963530732026809908075884559 : Int) * 1969062922170609786458594082816000000000000 + (-6922461563568302831806640706169477165037 : Int) * 98453146108530489322929704140800000000000000) * (2524439643808474085203325747200000000000000 : Int) = (-56306381146596182182591386208163639336831 : Int) * 98453146108530489322929704140800000000000000 * 1969062922170609786458594082816000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) = N3.frac (-56306381146596182182591386208163639336831) (2524439643808474085203325747200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (10501668918243252194445835108352 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((160769155120711544823555400789027 : Int) * 20195517150467792681626605977600 - (24691116386728080540864652577283 : Int) * 131270861478040652430572938854400) * (10501668918243252194445835108352 : Int) = (22151888558321704634812722935 : Int) * 131270861478040652430572938854400 * 20195517150467792681626605977600 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))) = N3.frac (22151888558321704634812722935) (10501668918243252194445835108352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (16408857684755081553821617356800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((20096144390127694271317012003791 : Int) * 262541722956081304861145877708800 - (320984513026021139888511833022077 : Int) * 16408857684755081553821617356800) * (262541722956081304861145877708800 : Int) = (553797216021968452560359038579 : Int) * 16408857684755081553821617356800 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))) = N3.frac (553797216021968452560359038579) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (10501668918243252194445835108352 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (196906292217060978645859408281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (22151888558321704634812722935 : Int) * (196906292217060978645859408281600000000000 : Int) = (356267501353082752897520893379884662697 : Int) * 93750000000 * 10501668918243252194445835108352 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)))) = N3.frac (356267501353082752897520893379884662697) (196906292217060978645859408281600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (24613286527132622330732426035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (553797216021968452560359038579 : Int) * (24613286527132622330732426035200000000000000 : Int) = (44533437835105324251739204849528399364449 : Int) * 93750000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)))) = N3.frac (44533437835105324251739204849528399364449) (24613286527132622330732426035200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (196906292217060978645859408281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-56306381169325832442233894813261444589583 : Int) * 196906292217060978645859408281600000000000 + (356267501353082752897520893379884662697 : Int) * 2524439643808474085203325747200000000000000) * (98453146108530489322929704140800000000000000 : Int) = (-2017815114927166088798361451027254007645237 : Int) * 2524439643808474085203325747200000000000000 * 196906292217060978645859408281600000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) = N3.frac (-2017815114927166088798361451027254007645237) (98453146108530489322929704140800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (24613286527132622330732426035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-56306381146596182182591386208163639336831 : Int) * 24613286527132622330732426035200000000000000 + (44533437835105324251739204849528399364449 : Int) * 2524439643808474085203325747200000000000000) * (98453146108530489322929704140800000000000000 : Int) = (-2017815113376829808114107242720268336678613 : Int) * 2524439643808474085203325747200000000000000 * 24613286527132622330732426035200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) = N3.frac (-2017815113376829808114107242720268336678613) (98453146108530489322929704140800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((320984513026021139888511833022077 : Int) * 52508344591216260972229175541760 - (63843551015549468349954520069569 : Int) * 262541722956081304861145877708800) * (32817715369510163107643234713600 : Int) = (220844743534224767342404084279 : Int) * 262541722956081304861145877708800 * 52508344591216260972229175541760 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))) = N3.frac (220844743534224767342404084279) (32817715369510163107643234713600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((24691116386728080540864652577283 : Int) * 262541722956081304861145877708800 - (319217755076962545366057757865243 : Int) * 20195517150467792681626605977600) * (65635430739020326215286469427200 : Int) = (441689487625625416295681409859 : Int) * 20195517150467792681626605977600 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))) = N3.frac (441689487625625416295681409859) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (3076660815891577791341553254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (220844743534224767342404084279 : Int) * (3076660815891577791341553254400000000000000 : Int) = (20704194706112727194816158133813845915721 : Int) * 93750000000 * 32817715369510163107643234713600 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)))) = N3.frac (20704194706112727194816158133813845915721) (3076660815891577791341553254400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (6153321631783155582683106508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (441689487625625416295681409859 : Int) * (6153321631783155582683106508800000000000000 : Int) = (41408389464460693290094506757985568590141 : Int) * 93750000000 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)))) = N3.frac (41408389464460693290094506757985568590141) (6153321631783155582683106508800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (3076660815891577791341553254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (6563543073902032621528646942720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2017815114927166088798361451027254007645237 : Int) * 3076660815891577791341553254400000000000000 + (20704194706112727194816158133813845915721 : Int) * 98453146108530489322929704140800000000000000) * (6563543073902032621528646942720000000000000 : Int) = (-90352058955437254570949626049680729222811 : Int) * 98453146108530489322929704140800000000000000 * 3076660815891577791341553254400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) = N3.frac (-90352058955437254570949626049680729222811) (6563543073902032621528646942720000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (6153321631783155582683106508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-2017815113376829808114107242720268336678613 : Int) * 6153321631783155582683106508800000000000000 + (41408389464460693290094506757985568590141 : Int) * 98453146108530489322929704140800000000000000) * (2524439643808474085203325747200000000000000 : Int) = (-34750791844755351678784490630576903570163 : Int) * 98453146108530489322929704140800000000000000 * 6153321631783155582683106508800000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) = N3.frac (-34750791844755351678784490630576903570163) (2524439643808474085203325747200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((319217755076962545366057757865243 : Int) * 131270861478040652430572938854400 - (158332063808030182670493262093883 : Int) * 262541722956081304861145877708800) * (20195517150467792681626605977600 : Int) = (196432881607860001928556436729 : Int) * 262541722956081304861145877708800 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) = N3.frac (196432881607860001928556436729) (20195517150467792681626605977600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((63843551015549468349954520069569 : Int) * 65635430739020326215286469427200 - (79166031903860086661756283426291 : Int) * 52508344591216260972229175541760) * (262541722956081304861145877708800 : Int) = (2553627462306995102747466642681 : Int) * 52508344591216260972229175541760 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) = N3.frac (2553627462306995102747466642681) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (20195517150467792681626605977600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (1893329732856355563902494310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (196432881607860001928556436729 : Int) * (1893329732856355563902494310400000000000000 : Int) = (18415582650540442299194305941415193563271 : Int) * 93750000000 * 20195517150467792681626605977600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo)))) = N3.frac (18415582650540442299194305941415193563271) (1893329732856355563902494310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (8204428842377540776910808678400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (2553627462306995102747466642681 : Int) * (8204428842377540776910808678400000000000000 : Int) = (79800858196242387806756000882865427785773 : Int) * 93750000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi)))) = N3.frac (79800858196242387806756000882865427785773) (8204428842377540776910808678400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (6563543073902032621528646942720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (1893329732856355563902494310400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-90352058955437254570949626049680729222811 : Int) * 1893329732856355563902494310400000000000000 + (18415582650540442299194305941415193563271 : Int) * 6563543073902032621528646942720000000000000) * (98453146108530489322929704140800000000000000 : Int) = (-397670586503455819006140481791620873052073 : Int) * 6563543073902032621528646942720000000000000 * 1893329732856355563902494310400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))))) = N3.frac (-397670586503455819006140481791620873052073) (98453146108530489322929704140800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (2524439643808474085203325747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (8204428842377540776910808678400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-34750791844755351678784490630576903570163 : Int) * 8204428842377540776910808678400000000000000 + (79800858196242387806756000882865427785773 : Int) * 2524439643808474085203325747200000000000000) * (32817715369510163107643234713600000000000000 : Int) = (-132556861196850020597174374666038035269027 : Int) * 2524439643808474085203325747200000000000000 * 8204428842377540776910808678400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))))) = N3.frac (-132556861196850020597174374666038035269027) (32817715369510163107643234713600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (10097758575233896340813302988800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-410594337259819817206850214283877 : Int) * 10097758575233896340813302988800 - (-6392968922434390023506858542661 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-244377145276525676595671892174691 : Int) * 262541722956081304861145877708800 * 10097758575233896340813302988800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))) = N3.frac (-244377145276525676595671892174691) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (10501668918243252194445835108352 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-16423773490367991940515552952051 : Int) * 65635430739020326215286469427200 - (-41554297999699769319883719147947 : Int) * 10501668918243252194445835108352) * (262541722956081304861145877708800 : Int) = (-244377145260400721233353947209487 : Int) * 10501668918243252194445835108352 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))) = N3.frac (-244377145260400721233353947209487) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-244377145276525676595671892174691 : Int) * (49226573054265244661464852070400000000000000 : Int) = (-35656859296255245573724423696558360285920581 : Int) * 187500000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)))) = N3.frac (-35656859296255245573724423696558360285920581) (49226573054265244661464852070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-244377145260400721233353947209487 : Int) * (49226573054265244661464852070400000000000000 : Int) = (-35656859293902467191515384248524620253884217 : Int) * 187500000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)))) = N3.frac (-35656859293902467191515384248524620253884217) (49226573054265244661464852070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 49226573054265244661464852070400000000000000 + (-35656859296255245573724423696558360285920581 : Int) * 1) * (49226573054265244661464852070400000000000000 : Int) = (-35656859296255245573724423696558360285920581 : Int) * 1 * 49226573054265244661464852070400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) = N3.frac (-35656859296255245573724423696558360285920581) (49226573054265244661464852070400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 49226573054265244661464852070400000000000000 + (-35656859293902467191515384248524620253884217 : Int) * 1) * (49226573054265244661464852070400000000000000 : Int) = (-35656859293902467191515384248524620253884217 : Int) * 1 * 49226573054265244661464852070400000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) = N3.frac (-35656859293902467191515384248524620253884217) (49226573054265244661464852070400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (631109910952118521300831436800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (10501668918243252194445835108352 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-1208569552086031937635763381917 : Int) * 10501668918243252194445835108352 - (-16423773490367991940515552952051 : Int) * 631109910952118521300831436800) * (262541722956081304861145877708800 : Int) = (-92170596408589487543588743076197 : Int) * 631109910952118521300831436800 * 10501668918243252194445835108352 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))) = N3.frac (-92170596408589487543588743076197) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (2019551715046779268162660597760 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-3867422566661237674135827141499 : Int) * 262541722956081304861145877708800 - (-410594337259819817206850214283877 : Int) * 2019551715046779268162660597760) * (262541722956081304861145877708800 : Int) = (-92170596406141080430807314110993 : Int) * 2019551715046779268162660597760 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))) = N3.frac (-92170596406141080430807314110993) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (78762516886824391458343763312640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-92170596408589487543588743076197 : Int) * (78762516886824391458343763312640000000000000 : Int) = (-6010248045473097474730983724034884569069457 : Int) * 300000000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)))) = N3.frac (-6010248045473097474730983724034884569069457) (78762516886824391458343763312640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (78762516886824391458343763312640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-92170596406141080430807314110993 : Int) * (78762516886824391458343763312640000000000000 : Int) = (-6010248045313442067936353771475904280417933 : Int) * 300000000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)))) = N3.frac (-6010248045313442067936353771475904280417933) (78762516886824391458343763312640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (78762516886824391458343763312640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-35656859296255245573724423696558360285920581 : Int) * 78762516886824391458343763312640000000000000 + (-6010248045473097474730983724034884569069457 : Int) * 49226573054265244661464852070400000000000000) * (131270861478040652430572938854400000000000000 : Int) = (-105102038199135817321150102730880435044237311 : Int) * 49226573054265244661464852070400000000000000 * 78762516886824391458343763312640000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) = N3.frac (-105102038199135817321150102730880435044237311) (131270861478040652430572938854400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (78762516886824391458343763312640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-35656859293902467191515384248524620253884217 : Int) * 78762516886824391458343763312640000000000000 + (-6010248045313442067936353771475904280417933 : Int) * 49226573054265244661464852070400000000000000) * (131270861478040652430572938854400000000000000 : Int) = (-105102038192595649290601614281858827811054467 : Int) * 49226573054265244661464852070400000000000000 * 78762516886824391458343763312640000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) = N3.frac (-105102038192595649290601614281858827811054467) (131270861478040652430572938854400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (2019551715046779268162660597760 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-557002435098135454104846481613287 : Int) * 2019551715046779268162660597760 - (-3867422566661237674135827141499 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-54237501432174556467188953218417 : Int) * 262541722956081304861145877708800 * 2019551715046779268162660597760 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))) = N3.frac (-54237501432174556467188953218417) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (631109910952118521300831436800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-69625304386800525667261963986173 : Int) * 631109910952118521300831436800 - (-1208569552086031937635763381917 : Int) * 32817715369510163107643234713600) * (32817715369510163107643234713600 : Int) = (-6779687678326864910202268126489 : Int) * 32817715369510163107643234713600 * 631109910952118521300831436800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))) = N3.frac (-6779687678326864910202268126489) (32817715369510163107643234713600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-54237501432174556467188953218417 : Int) * (131270861478040652430572938854400000000000000 : Int) = (-120905076913460356987229095531817816873613 : Int) * 500000000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)))) = N3.frac (-120905076913460356987229095531817816873613) (131270861478040652430572938854400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (16408857684755081553821617356800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-6779687678326864910202268126489 : Int) * (16408857684755081553821617356800000000000000 : Int) = (-15113134612633366601318303766806422544021 : Int) * 500000000000 * 32817715369510163107643234713600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)))) = N3.frac (-15113134612633366601318303766806422544021) (16408857684755081553821617356800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-105102038199135817321150102730880435044237311 : Int) * 131270861478040652430572938854400000000000000 + (-120905076913460356987229095531817816873613 : Int) * 131270861478040652430572938854400000000000000) * (32817715369510163107643234713600000000000000 : Int) = (-26305735819012319419534332956603063215277731 : Int) * 131270861478040652430572938854400000000000000 * 131270861478040652430572938854400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))))) = N3.frac (-26305735819012319419534332956603063215277731) (32817715369510163107643234713600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (131270861478040652430572938854400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (16408857684755081553821617356800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (26254172295608130486114587770880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-105102038192595649290601614281858827811054467 : Int) * 16408857684755081553821617356800000000000000 + (-15113134612633366601318303766806422544021 : Int) * 131270861478040652430572938854400000000000000) * (26254172295608130486114587770880000000000000 : Int) = (-21044588653899343244682432142398655838281327 : Int) * 131270861478040652430572938854400000000000000 * 16408857684755081553821617356800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))))) = N3.frac (-21044588653899343244682432142398655838281327) (26254172295608130486114587770880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (32817715369510163107643234713600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-148753985682038027733644991020643 : Int) * 32817715369510163107643234713600 - (-69625304386800525667261963986173 : Int) * 65635430739020326215286469427200) * (65635430739020326215286469427200 : Int) = (-9503376908436976399121063048297 : Int) * 65635430739020326215286469427200 * 32817715369510163107643234713600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo))) = N3.frac (-9503376908436976399121063048297) (65635430739020326215286469427200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (26254172295608130486114587770880 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-59501594272747716634403408959997 : Int) * 262541722956081304861145877708800 - (-557002435098135454104846481613287 : Int) * 26254172295608130486114587770880) * (262541722956081304861145877708800 : Int) = (-38013507629341712239187607986683 : Int) * 26254172295608130486114587770880 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi))) = N3.frac (-38013507629341712239187607986683) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-9503376908436976399121063048297 : Int) * (1 : Int) = (0 : Int) * 1 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-38013507629341712239187607986683 : Int) * (1 : Int) = (0 : Int) * 1 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-26305735819012319419534332956603063215277731 : Int) * 1 + (0 : Int) * 32817715369510163107643234713600000000000000) * (32817715369510163107643234713600000000000000 : Int) = (-26305735819012319419534332956603063215277731 : Int) * 32817715369510163107643234713600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo))))) = N3.frac (-26305735819012319419534332956603063215277731) (32817715369510163107643234713600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (26254172295608130486114587770880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (26254172295608130486114587770880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-21044588653899343244682432142398655838281327 : Int) * 1 + (0 : Int) * 26254172295608130486114587770880000000000000) * (26254172295608130486114587770880000000000000 : Int) = (-21044588653899343244682432142398655838281327 : Int) * 26254172295608130486114587770880000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi))))) = N3.frac (-21044588653899343244682432142398655838281327) (26254172295608130486114587770880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((262208370140824804016127644041659 : Int) * 131270861478040652430572938854400 - (158332063808030182670493262093883 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-54455757475235561324858880146107 : Int) * 262541722956081304861145877708800 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) = N3.frac (-54455757475235561324858880146107) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((262208370141444822710089034524261 : Int) * 65635430739020326215286469427200 - (79166031903860086661756283426291 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-54455757473995523936936099180903 : Int) * 262541722956081304861145877708800 * 65635430739020326215286469427200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) = N3.frac (-54455757473995523936936099180903) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (10097758575233896340813302988800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((149191257662443779792953147908659 : Int) * 52508344591216260972229175541760 - (59077183450958666059332470024253 : Int) * 262541722956081304861145877708800) * (10097758575233896340813302988800 : Int) = (-5622871522782675019373430854331 : Int) * 262541722956081304861145877708800 * 52508344591216260972229175541760 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo))) = N3.frac (-5622871522782675019373430854331) (10097758575233896340813302988800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((149191257712552031309534622391261 : Int) * 262541722956081304861145877708800 - (295385917254173311602700959638663 : Int) * 262541722956081304861145877708800) * (131270861478040652430572938854400 : Int) = (-73097329770810640146583168623701 : Int) * 262541722956081304861145877708800 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi))) = N3.frac (-73097329770810640146583168623701) (131270861478040652430572938854400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (10097758575233896340813302988800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-54455757475235561324858880146107 : Int) * 10097758575233896340813302988800 + (-5622871522782675019373430854331 : Int) * 262541722956081304861145877708800) * (262541722956081304861145877708800 : Int) = (-200650417067585111828568082358713 : Int) * 262541722956081304861145877708800 * 10097758575233896340813302988800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) = N3.frac (-200650417067585111828568082358713) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (131270861478040652430572938854400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-54455757473995523936936099180903 : Int) * 131270861478040652430572938854400 + (-73097329770810640146583168623701 : Int) * 262541722956081304861145877708800) * (52508344591216260972229175541760 : Int) = (-40130083403123360846020487285661 : Int) * 262541722956081304861145877708800 * 131270861478040652430572938854400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) = N3.frac (-40130083403123360846020487285661) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (1956088266939530557849600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-549258965844840000 : Int) * (157148464642155793327314923 : Int) * (1956088266939530557849600000000000000000 : Int) = (-2157880079336372381999845031767085863683 : Int) * 1193901530114459569 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-2157880079336372381999845031767085863683) (1956088266939530557849600000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (15648706135516244462796800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-549258965844840000 : Int) * (1257187716482548928405104471 : Int) * (15648706135516244462796800000000000000000 : Int) = (-17263040625701018384269085478302524406991 : Int) * 1193901530114459569 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-17263040625701018384269085478302524406991) (15648706135516244462796800000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (65635430739020326215286469427200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-41554297999699769319883719147947 : Int) * 262541722956081304861145877708800 - (149191257712552031309534622391261 : Int) * 65635430739020326215286469427200) * (262541722956081304861145877708800 : Int) = (-315408449711351108589069498983049 : Int) * 65635430739020326215286469427200 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo))) = N3.frac (-315408449711351108589069498983049) (262541722956081304861145877708800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (10097758575233896340813302988800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-6392968922434390023506858542661 : Int) * 262541722956081304861145877708800 - (149191257662443779792953147908659 : Int) * 10097758575233896340813302988800) * (52508344591216260972229175541760 : Int) = (-63081689929147584080826294003569 : Int) * 10097758575233896340813302988800 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi))) = N3.frac (-63081689929147584080826294003569) (52508344591216260972229175541760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (1956088266939530557849600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-2157880079336372381999845031767085863683 : Int) * 262541722956081304861145877708800 + (-315408449711351108589069498983049 : Int) * 1956088266939530557849600000000000000000) * (8012137541384317164951961600000000000000000 : Int) = (-18464178810313072432343652206387789605848693 : Int) * 1956088266939530557849600000000000000000 * 262541722956081304861145877708800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) = N3.frac (-18464178810313072432343652206387789605848693) (8012137541384317164951961600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (15648706135516244462796800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-17263040625701018384269085478302524406991 : Int) * 52508344591216260972229175541760 + (-63081689929147584080826294003569 : Int) * 15648706135516244462796800000000000000000) * (8012137541384317164951961600000000000000000 : Int) = (-18464178803707856971953885473931572428020017 : Int) * 15648706135516244462796800000000000000000 * 52508344591216260972229175541760 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) = N3.frac (-18464178803707856971953885473931572428020017) (8012137541384317164951961600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-18464178810313072432343652206387789605848693 : Int) * 1 + (0 : Int) * 8012137541384317164951961600000000000000000) * (8012137541384317164951961600000000000000000 : Int) = (-18464178810313072432343652206387789605848693 : Int) * 8012137541384317164951961600000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat)) = N3.frac (-18464178810313072432343652206387789605848693) (8012137541384317164951961600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-18464178803707856971953885473931572428020017 : Int) * 1 + (0 : Int) * 8012137541384317164951961600000000000000000) * (8012137541384317164951961600000000000000000 : Int) = (-18464178803707856971953885473931572428020017 : Int) * 8012137541384317164951961600000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat)) = N3.frac (-18464178803707856971953885473931572428020017) (8012137541384317164951961600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (262541722956081304861145877708800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (2003034385346079291237990400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-200650417067585111828568082358713 : Int) * 8012137541384317164951961600000000000000000 - (-18464178803707856971953885473931572428020017 : Int) * 262541722956081304861145877708800) * (2003034385346079291237990400000000000000000 : Int) = (3085203506258498729159674353417028544016723 : Int) * 262541722956081304861145877708800 * 8012137541384317164951961600000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat))) = N3.frac (3085203506258498729159674353417028544016723) (2003034385346079291237990400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (52508344591216260972229175541760 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (8012137541384317164951961600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1001517192673039645618995200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-40130083403123360846020487285661 : Int) * 8012137541384317164951961600000000000000000 - (-18464178810313072432343652206387789605848693 : Int) * 52508344591216260972229175541760) * (1001517192673039645618995200000000000000000 : Int) = (1542601754153144658023583828241768225877571 : Int) * 52508344591216260972229175541760 * 8012137541384317164951961600000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat))) = N3.frac (1542601754153144658023583828241768225877571) (1001517192673039645618995200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (98453146108530489322929704140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-397670586503455819006140481791620873052073 : Int) * (49226573054265244661464852070400000000000000 : Int) = (-397670586503455819006140481791620873052073 : Int) * 1 * 98453146108530489322929704140800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo)))))) = N3.frac (-397670586503455819006140481791620873052073) (49226573054265244661464852070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (16408857684755081553821617356800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-132556861196850020597174374666038035269027 : Int) * (16408857684755081553821617356800000000000000 : Int) = (-132556861196850020597174374666038035269027 : Int) * 1 * 32817715369510163107643234713600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi)))))) = N3.frac (-132556861196850020597174374666038035269027) (16408857684755081553821617356800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (2003034385346079291237990400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (16408857684755081553821617356800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (2051107210594385194227702169600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((3085203506258498729159674353417028544016723 : Int) * 16408857684755081553821617356800000000000000 - (-132556861196850020597174374666038035269027 : Int) * 2003034385346079291237990400000000000000000) * (2051107210594385194227702169600000000000000000 : Int) = (3175817998058308951234153334732291983481752727 : Int) * 2003034385346079291237990400000000000000000 * 16408857684755081553821617356800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))))))) = N3.frac (3175817998058308951234153334732291983481752727) (2051107210594385194227702169600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1001517192673039645618995200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (49226573054265244661464852070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (6153321631783155582683106508800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1542601754153144658023583828241768225877571 : Int) * 49226573054265244661464852070400000000000000 - (-397670586503455819006140481791620873052073 : Int) * 1001517192673039645618995200000000000000000) * (6153321631783155582683106508800000000000000000 : Int) = (9527454000829852756272666600941376588923305349 : Int) * 1001517192673039645618995200000000000000000 * 49226573054265244661464852070400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))))))) = N3.frac (9527454000829852756272666600941376588923305349) (6153321631783155582683106508800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (2051107210594385194227702169600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (26254172295608130486114587770880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (16408857684755081553821617356800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((3175817998058308951234153334732291983481752727 : Int) * 26254172295608130486114587770880000000000000 - (-21044588653899343244682432142398655838281327 : Int) * 2051107210594385194227702169600000000000000000) * (16408857684755081553821617356800000000000000000 : Int) = (38559411893153561137799746766857495766779851191 : Int) * 2051107210594385194227702169600000000000000000 * 26254172295608130486114587770880000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)))))) = N3.frac (38559411893153561137799746766857495766779851191) (16408857684755081553821617356800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (6153321631783155582683106508800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (32817715369510163107643234713600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (12306643263566311165366213017600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((9527454000829852756272666600941376588923305349 : Int) * 32817715369510163107643234713600000000000000 - (-26305735819012319419534332956603063215277731 : Int) * 6153321631783155582683106508800000000000000000) * (12306643263566311165366213017600000000000000000 : Int) = (28919558933789325294870708060608901883575759823 : Int) * 6153321631783155582683106508800000000000000000 * 32817715369510163107643234713600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)))))) = N3.frac (28919558933789325294870708060608901883575759823) (12306643263566311165366213017600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (56554771095 : Int) * (549755813888 : Int) = (56554771095 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G032082FS48.d.lo) = N3.frac (56554771095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (56554771947 : Int) * (549755813888 : Int) = (56554771947 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G032082FS48.d.hi) = N3.frac (56554771947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (16408857684755081553821617356800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (16408857684755081553821617356800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((38559411893153561137799746766857495766779851191 : Int) * 549755813888 - (56554771947 : Int) * 16408857684755081553821617356800000000000000000) * (16408857684755081553821617356800000000000000000 : Int) = (36871391174083620794501073995782495766779851191 : Int) * 16408857684755081553821617356800000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G032082FS48.d.hi)) = N3.frac (36871391174083620794501073995782495766779851191) (16408857684755081553821617356800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (12306643263566311165366213017600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (12306643263566311165366213017600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((28919558933789325294870708060608901883575759823 : Int) * 549755813888 - (56554771095 : Int) * 12306643263566311165366213017600000000000000000) * (12306643263566311165366213017600000000000000000 : Int) = (27653543413559446980975195097077651883575759823 : Int) * 12306643263566311165366213017600000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G032082FS48.d.lo)) = N3.frac (27653543413559446980975195097077651883575759823) (12306643263566311165366213017600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G032082D.lo = N3.frac (36871391174083620794501073995782495766779851191) (16408857684755081553821617356800000000000000000) := by simp only [q11EdgeS005G032082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G032082D.hi = N3.frac (27653543413559446980975195097077651883575759823) (12306643263566311165366213017600000000000000000) := by simp only [q11EdgeS005G032082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (16408857684755081553821617356800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (16408857684755081553821617356800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (36871391174083620794501073995782495766779851191 : Int) * 16408857684755081553821617356800000000000000000 = (36871391174083620794501073995782495766779851191 : Int) * 16408857684755081553821617356800000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.lo)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G032082FS48.d.hi)) = q11EdgeS005G032082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (12306643263566311165366213017600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (12306643263566311165366213017600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (27653543413559446980975195097077651883575759823 : Int) * 12306643263566311165366213017600000000000000000 = (27653543413559446980975195097077651883575759823 : Int) * 12306643263566311165366213017600000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E2.l.hi) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E2.a.hi)))) - (((q11EdgeS005G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * q11EdgeS005G032082E0.l.lo) + (q11EdgeS005G032082Yp * q11EdgeS005G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 0 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 5 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 6 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 7 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082PE.getD 8 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 0 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 1 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 2 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 4 dflt).l.hi) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G032082Xp * (q11EdgeS005G032082FE.getD 3 dflt).l.lo) + (q11EdgeS005G032082Yp * (q11EdgeS005G032082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G032082FS48.d.lo)) = q11EdgeS005G032082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G032082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S = q11EdgeS005G032082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S q11EdgeS005G032082X q11EdgeS005G032082Y q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 q11EdgeS005G032082W
    q11EdgeS005G032082X_exact q11EdgeS005G032082Y_exact q11EdgeS005G032082PE_exact q11EdgeS005G032082FE_exact q11EdgeS005G032082E0_exact q11EdgeS005G032082E2_exact q11LiteralS005G032082FS48_exact q11EdgeS005G032082WCore_exact
theorem q11EdgeS005G032082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S = (q11EdgeS005G032082W, q11EdgeS005G032082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S q11EdgeS005G032082X q11EdgeS005G032082Y q11EdgeS005G032082Xp q11EdgeS005G032082Yp q11EdgeS005G032082PE q11EdgeS005G032082FE q11EdgeS005G032082E0 q11EdgeS005G032082E2 q11LiteralS005G032082FS48 q11EdgeS005G032082W q11EdgeS005G032082D
    q11EdgeS005G032082X_exact q11EdgeS005G032082Y_exact q11EdgeS005G032082Xp_exact q11EdgeS005G032082Yp_exact q11EdgeS005G032082PE_exact q11EdgeS005G032082FE_exact q11EdgeS005G032082E0_exact q11EdgeS005G032082E2_exact q11LiteralS005G032082FS48_exact q11EdgeS005G032082WCore_exact q11EdgeS005G032082DCore_exact
def q11EdgeS005G032082TAtanMagnitude : Rat := ((1074198087 : Rat) / 200000000)
def q11EdgeS005G032082TAtanReduced : Rat := ((200000000 : Rat) / 1074198087)
def q11EdgeS005G032082TAtanRatio : Rat := ((-274198087 : Rat) / 4496792348)
def q11EdgeS005G032082TAtanDown : Rat := ((-2095132219 : Rat) / 34359738368)
def q11EdgeS005G032082TAtanUp : Rat := ((-67044231007 : Rat) / 1099511627776)
def q11EdgeS005G032082TAtanIndex : Nat := 1
theorem q11EdgeS005G032082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G032082T = q11EdgeS005G032082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G032082T = N3.frac (1074198087) (200000000) := by simp only [q11LiteralS005G032082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (200000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 200000000 ≤ (1074198087 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G032082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082TAtanMagnitude = N3.frac (1074198087) (200000000) := by simp only [q11EdgeS005G032082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1074198087 : Int) * 200000000 = (1074198087 : Int) * 200000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G032082T = q11EdgeS005G032082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G032082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082TAtanMagnitude = q11EdgeS005G032082TAtanReduced := by
  have hBridge1 : q11EdgeS005G032082TAtanMagnitude = N3.frac (1074198087) (200000000) := by simp only [q11EdgeS005G032082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G032082TAtanReduced = N3.frac (200000000) (1074198087) := by simp only [q11EdgeS005G032082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (200000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 200000000 < (1074198087 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G032082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 200000000 * (1074198087 : Int) = (200000000 : Int) * 1 * (1074198087 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G032082TAtanMagnitude) = N3.frac (200000000) (1074198087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G032082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G032082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G032082TAtanMagnitude) = N3.frac (200000000) (1074198087) := hBridge14.trans hBridge13
  have hInt16 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200000000 : Int) * 1074198087 = (200000000 : Int) * 1074198087 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G032082TAtanMagnitude) = q11EdgeS005G032082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G032082TAtanIndex_exact : atIdx q11EdgeS005G032082TAtanReduced = q11EdgeS005G032082TAtanIndex := by
  have hBridge1 : q11EdgeS005G032082TAtanReduced = N3.frac (200000000) (1074198087) := by simp only [q11EdgeS005G032082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1074198087 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1074198087 ≤ (200000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (1074198087 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (200000000 : Int) * 8 < (3 : Int) * 1074198087 := by decide +kernel
  have hBridge33 : q11EdgeS005G032082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G032082TAtanIndex]
theorem q11EdgeS005G032082TAtanRatio_exact : (q11EdgeS005G032082TAtanReduced - (q11EdgeS005G032082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082TAtanReduced * ((q11EdgeS005G032082TAtanIndex : Rat) / 4)) = q11EdgeS005G032082TAtanRatio := by
  have hBridge1 : q11EdgeS005G032082TAtanReduced = N3.frac (200000000) (1074198087) := by simp only [q11EdgeS005G032082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G032082TAtanRatio = N3.frac (-274198087) (4496792348) := by simp only [q11EdgeS005G032082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G032082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G032082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4296792348 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((200000000 : Int) * 4 - (1 : Int) * 1074198087) * (4296792348 : Int) = (-274198087 : Int) * 1074198087 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G032082TAtanReduced - ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-274198087) (4296792348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200000000 : Int) * (1 : Int) * (1074198087 : Int) = (50000000 : Int) * 1074198087 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082TAtanReduced * ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (50000000) (1074198087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1074198087 + (50000000 : Int) * 1) * (1074198087 : Int) = (1124198087 : Int) * 1 * 1074198087 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G032082TAtanReduced * ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1124198087) (1074198087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4296792348 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1074198087 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4496792348 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1124198087 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-274198087 : Int) * 1074198087 * (4496792348 : Int) = (-274198087 : Int) * 4296792348 * (1124198087 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G032082TAtanReduced - ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082TAtanReduced * ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-274198087) (4496792348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (4496792348 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4496792348 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-274198087 : Int) * 4496792348 = (-274198087 : Int) * 4496792348 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082TAtanReduced - ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082TAtanReduced * ((q11EdgeS005G032082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082TAtanDown_exact : rdn q11EdgeS005G032082TAtanRatio = q11EdgeS005G032082TAtanDown := by
  have hBridge1 : q11EdgeS005G032082TAtanRatio = N3.frac (-274198087) (4496792348) := by simp only [q11EdgeS005G032082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (4496792348 : Nat) := by decide +kernel
  have hInt3 : (-67044231008 : Int) * 4496792348 ≤ (-274198087 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-274198087 : Int) * 1099511627776 < ((-67044231008 : Int)+1) * 4496792348 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G032082TAtanRatio * (1099511627776 : Rat)⌋ = (-67044231008 : Int) := N3.floor_mul (-67044231008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G032082TAtanRatio) = N3.frac (-67044231008) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-67044231008 : Int) * 34359738368 = (-2095132219 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G032082TAtanRatio) = q11EdgeS005G032082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G032082TAtanUp_exact : rup q11EdgeS005G032082TAtanRatio = q11EdgeS005G032082TAtanUp := by
  have hBridge1 : q11EdgeS005G032082TAtanRatio = N3.frac (-274198087) (4496792348) := by simp only [q11EdgeS005G032082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G032082TAtanRatio) = N3.frac (274198087) (4496792348) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-274198087) (4496792348))
  have hInt3 : 0 < (4496792348 : Nat) := by decide +kernel
  have hInt4 : (67044231007 : Int) * 4496792348 ≤ (274198087 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (274198087 : Int) * 1099511627776 < ((67044231007 : Int)+1) * 4496792348 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G032082TAtanRatio) * (1099511627776 : Rat)⌋ = (67044231007 : Int) := N3.floor_mul (67044231007 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G032082TAtanRatio) = N3.frac (-67044231007) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082TAtanUp = N3.frac (-67044231007) (1099511627776) := by simp only [q11EdgeS005G032082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-67044231007 : Int) * 1099511627776 = (-67044231007 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G032082TAtanRatio) = q11EdgeS005G032082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G032082TAtanH0 : Rat := ((7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS005G032082TAtanH1 : Rat := ((2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS005G032082TAtanH2 : Rat := ((1137314890408305580595896710089314543185814750025787525711348937837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G032082TAtanH3 : Rat := ((137588037709671331971491782799773608630963919 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G032082TAtanH4 : Rat := ((12947001616755697562015 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G032082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082TAtanP1 : Rat := ((4389579015091863961 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G032082TAtanP2 : Rat := ((19268403929734858455889195817330609521 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G032082TAtanP3 : Rat := ((84580181544277741099099926902512542175425424052143372681 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G032082TAtanP4 : Rat := ((371271389999421736158968524700798818727625153093178950805376449969375849441 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G032082TAtanP5 : Rat := ((1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G032082TAtanP6 : Rat := ((7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G032082TAtanH6_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 6 0 = q11EdgeS005G032082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G032082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G032082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G032082TAtanH5_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 5 1 = q11EdgeS005G032082TAtanH5 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-4389579015091863961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH6)) = q11EdgeS005G032082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 5 0 q11EdgeS005G032082TAtanH6 q11EdgeS005G032082TAtanH5
    q11EdgeS005G032082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_dfca3d6fe363188f : q11EdgeS005G032082TAtanH4 = N3.frac (12947001616755697562015) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanH4_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 4 2 = q11EdgeS005G032082TAtanH4 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-4389579015091863961 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-4389579015091863961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH5) = N3.frac (-4389579015091863961) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-4389579015091863961 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12947001616755697562015 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH5)) = N3.frac (12947001616755697562015) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH4 = N3.frac (12947001616755697562015) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dfca3d6fe363188f
  have hInt23 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (12947001616755697562015 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12947001616755697562015 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH5)) = q11EdgeS005G032082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 4 1 q11EdgeS005G032082TAtanH5 q11EdgeS005G032082TAtanH4
    q11EdgeS005G032082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0b5571ebfedd5523 : q11EdgeS005G032082TAtanH3 = N3.frac (137588037709671331971491782799773608630963919) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanH3_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 3 3 = q11EdgeS005G032082TAtanH3 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH4 = N3.frac (12947001616755697562015) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dfca3d6fe363188f
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-4389579015091863961 : Int) * (12947001616755697562015 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-56831886605271245251496287462589741041415 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH4) = N3.frac (-56831886605271245251496287462589741041415) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-56831886605271245251496287462589741041415 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137588037709671331971491782799773608630963919 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH4)) = N3.frac (137588037709671331971491782799773608630963919) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH3 = N3.frac (137588037709671331971491782799773608630963919) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0b5571ebfedd5523
  have hInt23 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (137588037709671331971491782799773608630963919 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137588037709671331971491782799773608630963919 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH4)) = q11EdgeS005G032082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 3 2 q11EdgeS005G032082TAtanH4 q11EdgeS005G032082TAtanH3
    q11EdgeS005G032082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_78be85d842934bc1 : q11EdgeS005G032082TAtanH2 = N3.frac (1137314890408305580595896710089314543185814750025787525711348937837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanH2_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 2 4 = q11EdgeS005G032082TAtanH2 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH3 = N3.frac (137588037709671331971491782799773608630963919) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0b5571ebfedd5523
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-4389579015091863961 : Int) * (137588037709671331971491782799773608630963919 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-603953563058041323499386684585871353444240971656663917847423159 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH3) = N3.frac (-603953563058041323499386684585871353444240971656663917847423159) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-603953563058041323499386684585871353444240971656663917847423159 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1137314890408305580595896710089314543185814750025787525711348937837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH3)) = N3.frac (1137314890408305580595896710089314543185814750025787525711348937837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH2 = N3.frac (1137314890408305580595896710089314543185814750025787525711348937837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_78be85d842934bc1
  have hInt23 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1137314890408305580595896710089314543185814750025787525711348937837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1137314890408305580595896710089314543185814750025787525711348937837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH3)) = q11EdgeS005G032082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 2 3 q11EdgeS005G032082TAtanH3 q11EdgeS005G032082TAtanH2
    q11EdgeS005G032082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5afa4ed2538972b3 : q11EdgeS005G032082TAtanH1 = N3.frac (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanH1_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 1 5 = q11EdgeS005G032082TAtanH1 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH2 = N3.frac (1137314890408305580595896710089314543185814750025787525711348937837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_78be85d842934bc1
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-4389579015091863961 : Int) * (1137314890408305580595896710089314543185814750025787525711348937837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-4992333576487801209028327251647537706638436770102622133660903939128068546637849592357 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH2) = N3.frac (-4992333576487801209028327251647537706638436770102622133660903939128068546637849592357) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-4992333576487801209028327251647537706638436770102622133660903939128068546637849592357 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH2)) = N3.frac (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH1 = N3.frac (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5afa4ed2538972b3
  have hInt23 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH2)) = q11EdgeS005G032082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 1 4 q11EdgeS005G032082TAtanH2 q11EdgeS005G032082TAtanH1
    q11EdgeS005G032082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_2a347f64b303e85e : q11EdgeS005G032082TAtanH0 = N3.frac (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanH0_exact : hsum (-q11EdgeS005G032082TAtanDown ^ 2) 0 6 = q11EdgeS005G032082TAtanH0 := by
  have hBridge1 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (-4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082TAtanH1 = N3.frac (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5afa4ed2538972b3
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-4389579015091863961 : Int) * (2238790236944229275702950175129516799465341462335118524912182429309306380865377965800923 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-9827346643282930692988144899697335912496067204090578123439907006650762488763216037031987496131440324236003 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH1) = N3.frac (-9827346643282930692988144899697335912496067204090578123439907006650762488763216037031987496131440324236003) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-9827346643282930692988144899697335912496067204090578123439907006650762488763216037031987496131440324236003 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH1)) = N3.frac (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082TAtanH0 = N3.frac (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2a347f64b303e85e
  have hInt23 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G032082TAtanDown ^ 2)) * q11EdgeS005G032082TAtanH1)) = q11EdgeS005G032082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G032082TAtanDown ^ 2) 0 5 q11EdgeS005G032082TAtanH1 q11EdgeS005G032082TAtanH0
    q11EdgeS005G032082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G032082TAtanP0_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G032082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_d8e45f4947734cb4 : q11EdgeS005G032082TAtanP1 = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP1_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082TAtanP1 := by
  have hBridge1 : q11EdgeS005G032082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP0 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP1 = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d8e45f4947734cb4
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4389579015091863961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (4389579015091863961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP0 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 0 q11EdgeS005G032082TAtanP0 q11EdgeS005G032082TAtanP1 q11EdgeS005G032082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_952fb2d65f1ac853 : q11EdgeS005G032082TAtanP2 = N3.frac (19268403929734858455889195817330609521) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP2_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082TAtanP2 := by
  have hBridge1 : q11EdgeS005G032082TAtanP1 = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d8e45f4947734cb4
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4389579015091863961 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (19268403929734858455889195817330609521 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP1 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (19268403929734858455889195817330609521) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP2 = N3.frac (19268403929734858455889195817330609521) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_952fb2d65f1ac853
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19268403929734858455889195817330609521 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (19268403929734858455889195817330609521 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP1 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 1 q11EdgeS005G032082TAtanP1 q11EdgeS005G032082TAtanP2 q11EdgeS005G032082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_28e53d0704bd1185 : q11EdgeS005G032082TAtanP3 = N3.frac (84580181544277741099099926902512542175425424052143372681) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP3_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082TAtanP3 := by
  have hBridge1 : q11EdgeS005G032082TAtanP2 = N3.frac (19268403929734858455889195817330609521) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_952fb2d65f1ac853
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (19268403929734858455889195817330609521 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (84580181544277741099099926902512542175425424052143372681 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP2 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (84580181544277741099099926902512542175425424052143372681) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP3 = N3.frac (84580181544277741099099926902512542175425424052143372681) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_28e53d0704bd1185
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84580181544277741099099926902512542175425424052143372681 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (84580181544277741099099926902512542175425424052143372681 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP2 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 2 q11EdgeS005G032082TAtanP2 q11EdgeS005G032082TAtanP3 q11EdgeS005G032082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_4326e7573d359c94 : q11EdgeS005G032082TAtanP4 = N3.frac (371271389999421736158968524700798818727625153093178950805376449969375849441) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP4_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082TAtanP4 := by
  have hBridge1 : q11EdgeS005G032082TAtanP3 = N3.frac (84580181544277741099099926902512542175425424052143372681) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_28e53d0704bd1185
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (84580181544277741099099926902512542175425424052143372681 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (371271389999421736158968524700798818727625153093178950805376449969375849441 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP3 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (371271389999421736158968524700798818727625153093178950805376449969375849441) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP4 = N3.frac (371271389999421736158968524700798818727625153093178950805376449969375849441) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4326e7573d359c94
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371271389999421736158968524700798818727625153093178950805376449969375849441 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (371271389999421736158968524700798818727625153093178950805376449969375849441 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP3 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 3 q11EdgeS005G032082TAtanP3 q11EdgeS005G032082TAtanP4 q11EdgeS005G032082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_03da8a622549c40d : q11EdgeS005G032082TAtanP5 = N3.frac (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP5_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082TAtanP5 := by
  have hBridge1 : q11EdgeS005G032082TAtanP4 = N3.frac (371271389999421736158968524700798818727625153093178950805376449969375849441) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4326e7573d359c94
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (371271389999421736158968524700798818727625153093178950805376449969375849441 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP4 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP5 = N3.frac (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_03da8a622549c40d
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP4 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 4 q11EdgeS005G032082TAtanP4 q11EdgeS005G032082TAtanP5 q11EdgeS005G032082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_7add528247bc044e : q11EdgeS005G032082TAtanP6 = N3.frac (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanP6_exact : (q11EdgeS005G032082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082TAtanP6 := by
  have hBridge1 : q11EdgeS005G032082TAtanP5 = N3.frac (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_03da8a622549c40d
  have hBridge2 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-2095132219 : Int) * (-2095132219 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4389579015091863961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge7 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G032082TAtanDown ^ 2) = (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanDown) := pow_two q11EdgeS005G032082TAtanDown
  have hBridge9 : (q11EdgeS005G032082TAtanDown ^ 2) = N3.frac (4389579015091863961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1629725102445448975669597608465195422776914092156421288781368634463575642144318274842389895801 : Int) * (4389579015091863961 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G032082TAtanP5 * (q11EdgeS005G032082TAtanDown ^ 2)) = N3.frac (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G032082TAtanP6 = N3.frac (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7add528247bc044e
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082TAtanP5 * (q11EdgeS005G032082TAtanDown ^ 2)) = q11EdgeS005G032082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082TAtanDown ^ 2) 5 q11EdgeS005G032082TAtanP5 q11EdgeS005G032082TAtanP6 q11EdgeS005G032082TAtanP5_exact hBridge19
def q11EdgeS005G032082TAtanSeries : QI := ⟨((-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531 : Rat) / (45045 * 2 ^ 455)), ((-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS005G032082TAtanShifted : QI := ⟨((73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957 : Rat) / (4295825958251953125 * 2 ^ 455)), ((73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G032082TAtanPositive : QI := ⟨((554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Rat) / (4295825958251953125 * 2 ^ 455)), ((554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G032082TAtanValue : QI := ⟨((762356630305 : Rat) / 549755813888), ((381178315153 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_757b71032be2c94c : q11EdgeS005G032082TAtanSeries.lo = N3.frac (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_89ec1161c49fa46f : q11EdgeS005G032082TAtanSeries.hi = N3.frac (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G032082TAtanSeries_exact : atser q11EdgeS005G032082TAtanRatio = q11EdgeS005G032082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G032082TAtanRatio q11EdgeS005G032082TAtanDown q11EdgeS005G032082TAtanUp q11EdgeS005G032082TAtanH0 q11EdgeS005G032082TAtanP6 q11EdgeS005G032082TAtanSeries
    q11EdgeS005G032082TAtanDown_exact q11EdgeS005G032082TAtanUp_exact q11EdgeS005G032082TAtanH0_exact q11EdgeS005G032082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G032082TAtanSeries.lo = N3.frac (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_757b71032be2c94c
      have hBridge3 : q11EdgeS005G032082TAtanSeries.hi = N3.frac (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_89ec1161c49fa46f
      have hBridge4 : q11EdgeS005G032082TAtanDown = N3.frac (-2095132219) (34359738368) := by simp only [q11EdgeS005G032082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G032082TAtanUp = N3.frac (-67044231007) (1099511627776) := by simp only [q11EdgeS005G032082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G032082TAtanH0 = N3.frac (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2a347f64b303e85e
      have hBridge7 : q11EdgeS005G032082TAtanP6 = N3.frac (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7add528247bc044e
      have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-2095132219 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
      have hBridge11 : q11EdgeS005G032082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G032082TAtanDown) = N3.frac (2095132219) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2095132219) (34359738368))
      have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt16 : (-2095132219 : Int) * (7937145357762314857038506257322033913947601620264003515627305421469037003157836643925582299030454063587536157 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-16629368965934107601003753383348497911722293632391717051520037584673153736219188295027318113034796770821721729358142383 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) = N3.frac (-16629368965934107601003753383348497911722293632391717051520037584673153736219188295027318113034796770821721729358142383) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (2095132219 : Int) * (7153807110062981009104280964941410049285335107562959934596158571992698806384834269439652729427814802549657127761 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) = N3.frac (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt34 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt36 : ((-16629368965934107601003753383348497911722293632391717051520037584673153736219188295027318113034796770821721729358142383 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) - (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt39 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt41 : ((-16629368965934107601003753383348497911722293632391717051520037584673153736219188295027318113034796770821721729358142383 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (14988171764804230631359511380477157641548083508066987929978544577814934302019709190878343509595504227586909995775070431659 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-255222417566999560287590429221950146394497827549458080171483248871180129456679740097282719743340696562069056994143601567211488440021250753661 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) + (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-255222417566999560287590429221950146394497827549458080171483248871180129456679740097282719743340696562069056994143601567211488440021250753661) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-67044231007 : Int) * 34359738368 - (-2095132219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
      have hBridge47 : (q11EdgeS005G032082TAtanUp - q11EdgeS005G032082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt51 : ((-255222417566999560287590429221950146394497827549458080171483248871180129456679740097282719743340696562069056994143601567211488440021250753661 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) + (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G032082TAtanUp - q11EdgeS005G032082TAtanDown)) = N3.frac (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt55 : (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) - (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G032082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt59 : (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G032082TAtanDown * q11EdgeS005G032082TAtanH0) + (((-q11EdgeS005G032082TAtanDown) * q11EdgeS005G032082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G032082TAtanUp - q11EdgeS005G032082TAtanDown)) = q11EdgeS005G032082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_005c30840cbe6682 : q11EdgeS005G032082TAtanShifted.lo = N3.frac (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_aeb0a7167eb2f200 : q11EdgeS005G032082TAtanShifted.hi = N3.frac (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G032082TAtanShifted_exact : atanS q11EdgeS005G032082TAtanReduced = q11EdgeS005G032082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G032082TAtanReduced q11EdgeS005G032082TAtanRatio q11EdgeS005G032082TAtanIndex q11EdgeS005G032082TAtanSeries q11EdgeS005G032082TAtanShifted
    q11EdgeS005G032082TAtanIndex_exact q11EdgeS005G032082TAtanRatio_exact q11EdgeS005G032082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G032082TAtanShifted.lo = N3.frac (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_005c30840cbe6682
      have hBridge3 : q11EdgeS005G032082TAtanShifted.hi = N3.frac (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_aeb0a7167eb2f200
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
      have hBridge22 : q11EdgeS005G032082TAtanSeries.lo = N3.frac (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_757b71032be2c94c
      have hBridge23 : q11EdgeS005G032082TAtanSeries.hi = N3.frac (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_89ec1161c49fa46f
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((61244665781716038543 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-255222417566999664155620759315268421715911694256160536099701959775406484207993664354777432739925389348989578490987898744497759161259342150531 : Int) * 250000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957 : Int) * 250000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G032082TAtanSeries.lo) = N3.frac (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((122489331563432077087 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-255222417563188070224978365460057151188054797598857057586635114788277472818838382162404045238035653620084164193380754060566089761644903679101 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019 : Int) * 500000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G032082TAtanSeries.hi) = N3.frac (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G032082TAtanSeries.lo) = q11EdgeS005G032082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G032082TAtanSeries.hi) = q11EdgeS005G032082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G032082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_c6ee96da3d05813e : q11EdgeS005G032082TAtanPositive.lo = N3.frac (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b822d179a0bfa37 : q11EdgeS005G032082TAtanPositive.hi = N3.frac (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G032082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082TAtanPositive_exact : atanP q11EdgeS005G032082TAtanMagnitude = q11EdgeS005G032082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082TAtanMagnitude q11EdgeS005G032082TAtanReduced q11EdgeS005G032082TAtanShifted q11EdgeS005G032082TAtanPositive q11EdgeS005G032082TAtanReduced_exact q11EdgeS005G032082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G032082TAtanMagnitude = N3.frac (1074198087) (200000000) := by simp only [q11EdgeS005G032082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082TAtanShifted.lo = N3.frac (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_005c30840cbe6682
  have hBridge3 : q11EdgeS005G032082TAtanShifted.hi = N3.frac (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_aeb0a7167eb2f200
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (200000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 200000000 < (1074198087 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (73569172561606332642819268761715218484801289926001917618756500450877577531304200453544986816296436963362803516837582023399195525987730479596494195694528019 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082TAtanShifted.hi) = N3.frac (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (73569172561242830718397581717457048614580701705935831749820291019160464670848449792264458455399835653615121620367137962552207455235822270025217251593918957 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082TAtanShifted.lo) = N3.frac (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082TAtanPositive.lo = N3.frac (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c6ee96da3d05813e
  have hBridge46 : q11EdgeS005G032082TAtanPositive.hi = N3.frac (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6b822d179a0bfa37
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082TAtanShifted.hi) = q11EdgeS005G032082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082TAtanShifted.lo) = q11EdgeS005G032082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082TAtanValue_exact : atanI q11LiteralS005G032082T = q11EdgeS005G032082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G032082T q11EdgeS005G032082TAtanMagnitude q11EdgeS005G032082TAtanPositive q11EdgeS005G032082TAtanValue q11EdgeS005G032082TAtanMagnitude_exact q11EdgeS005G032082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G032082T = N3.frac (1074198087) (200000000) := by simp only [q11LiteralS005G032082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082TAtanPositive.lo = N3.frac (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c6ee96da3d05813e
  have hBridge3 : q11EdgeS005G032082TAtanPositive.hi = N3.frac (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6b822d179a0bfa37
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (200000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 200000000 ≤ (1074198087 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G032082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (1524713260610 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284225241222448485100452423018781951006665720384960111771734563895781532625994700247187469545791483092600389218043909330652685020802946287144883527285211136 rfl
  have hInt11 : (554221099963241899017655714779477364990007663520370194942115209190009364541683311356399788953964680337106614259120354868806558211851067222162585591183546861 : Int) * 1099511627776 < ((1524713260610 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115438459166902252018618511140338706341476065408011592639639044772332441166339399560286601247683612252669969494776647127062965984579709712855116472714788863 rfl
  have hBridge12 : (rdn q11EdgeS005G032082TAtanPositive.lo) = N3.frac (1524713260610) 1099511627776 := root129_rdn_cert (1524713260610 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1524713260612 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 284236135650869826340104966980494653442114893427243985265256787470766091612028848463974041007821004523428998934621860067905256534357965947503588781512982527 rfl
  have hInt15 : (554221099963605400944075720325682288545823606411231884097792127550691335924195930061020887183822952145891666509558174406379898076167078214022440790311069203 : Int) * 1099511627776 ≤ (1524713260612 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115427564738480910778965967178626003906026892365727719146116821197347882180305251343500029785654090821841359778198696389810394471024690052496411218487017472 rfl
  have hBridge16 : (rup q11EdgeS005G032082TAtanPositive.hi) = N3.frac (1524713260612) 1099511627776 := root129_rup_cert (1524713260612 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G032082TAtanValue.lo = N3.frac (762356630305) (549755813888) := by simp only [q11EdgeS005G032082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G032082TAtanValue.hi = N3.frac (381178315153) (274877906944) := by simp only [q11EdgeS005G032082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1524713260610 : Int) * 549755813888 = (762356630305 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G032082TAtanPositive.lo) = q11EdgeS005G032082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1524713260612 : Int) * 274877906944 = (381178315153 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G032082TAtanPositive.hi) = q11EdgeS005G032082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G032082T : QI := ⟨((762356630305 : Rat) / 274877906944), ((381178315153 : Rat) / 137438953472)⟩
theorem q11EdgeS005G032082T_exact : smul 2 (atanI q11LiteralS005G032082T) = q11EdgeS005G032082T := by
  exact q11TFromAtan082_exact q11LiteralS005G032082T q11EdgeS005G032082TAtanValue q11EdgeS005G032082T q11EdgeS005G032082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G032082TAtanValue.lo = N3.frac (762356630305) (549755813888) := by simp only [q11EdgeS005G032082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G032082TAtanValue.hi = N3.frac (381178315153) (274877906944) := by simp only [q11EdgeS005G032082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G032082T.lo = N3.frac (762356630305) (274877906944) := by simp only [q11EdgeS005G032082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G032082T.hi = N3.frac (381178315153) (137438953472) := by simp only [q11EdgeS005G032082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (762356630305 : Int) * (274877906944 : Int) = (762356630305 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G032082TAtanValue.lo) = N3.frac (762356630305) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (762356630305 : Int) * 274877906944 = (762356630305 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G032082TAtanValue.lo) = q11EdgeS005G032082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (381178315153 : Int) * (137438953472 : Int) = (381178315153 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G032082TAtanValue.hi) = N3.frac (381178315153) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (381178315153 : Int) * 137438953472 = (381178315153 : Int) * 137438953472 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G032082TAtanValue.hi) = q11EdgeS005G032082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
