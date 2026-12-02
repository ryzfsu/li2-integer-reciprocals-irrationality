/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G032.LiteralCoordinates
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11LiteralS005G032082FS00 : FS := ⟨((1 : Rat) / 1), ((-1113901530114459569 : Rat) / 1193901530114459569), ((0 : Rat) / 1), ((429679234800000000 : Rat) / 1193901530114459569), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G032082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 0 = q11LiteralS005G032082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S q11LiteralS005G032082FS00 ?_
  have hBridge1 : q11LiteralS005G032082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS00.c1 = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS00.s1 = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G032082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-1113901530114459569 : Int) * 1193901530114459569 = (-1113901530114459569 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge21 : q11LiteralS005G032082C = q11LiteralS005G032082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G032082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (429679234800000000 : Int) * 1193901530114459569 = (429679234800000000 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge29 : q11LiteralS005G032082S = q11LiteralS005G032082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G032082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G032082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G032082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G032082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G032082FS01 : FS := ⟨((-1113901530114459569 : Rat) / 1193901530114459569), ((1056152373973020747037582132935665761 : Rat) / 1425400863609647809117582132935665761), ((429679234800000000 : Rat) / 1193901530114459569), ((-957240714204260288046915602400000000 : Rat) / 1425400863609647809117582132935665761), ⟨((-109823561347 : Rat) / 274877906944), ((-439294245385 : Rat) / 1099511627776)⟩, ⟨((169454489563 : Rat) / 1099511627776), ((169454489565 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G032082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 1 = q11LiteralS005G032082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 0 q11LiteralS005G032082FS00 q11LiteralS005G032082FS01
    q11LiteralS005G032082FS00_exact ?_
  have hBridge1 : q11LiteralS005G032082FS01.c0 = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS01.c1 = N3.frac (1056152373973020747037582132935665761) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS01.s0 = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS01.s1 = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS01.v.lo = N3.frac (-109823561347) (274877906944) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS01.v.hi = N3.frac (-439294245385) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS01.d.lo = N3.frac (169454489563) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS01.d.hi = N3.frac (169454489565) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS00.c1 = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS00.s1 = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G032082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (-1113901530114459569 : Int) * (1425400863609647809117582132935665761 : Int) = (2481553237582668556155164265871331522 : Int) * 1193901530114459569 * 1193901530114459569 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.c1) = N3.frac (2481553237582668556155164265871331522) (1425400863609647809117582132935665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2481553237582668556155164265871331522 : Int) * 1 - (1 : Int) * 1425400863609647809117582132935665761) * (1425400863609647809117582132935665761 : Int) = (1056152373973020747037582132935665761 : Int) * 1425400863609647809117582132935665761 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.c1) - q11LiteralS005G032082FS00.c0) = N3.frac (1056152373973020747037582132935665761) (1425400863609647809117582132935665761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (429679234800000000 : Int) * (1425400863609647809117582132935665761 : Int) = (-957240714204260288046915602400000000 : Int) * 1193901530114459569 * 1193901530114459569 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.s1) = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-957240714204260288046915602400000000 : Int) * 1 - (0 : Int) * 1425400863609647809117582132935665761) * (1425400863609647809117582132935665761 : Int) = (-957240714204260288046915602400000000 : Int) * 1425400863609647809117582132935665761 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.s1) - q11LiteralS005G032082FS00.s0) = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (429679234800000000 : Int) * (1193901530114459569 : Int) = (429679234800000000 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) = N3.frac (429679234800000000) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1193901530114459569 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-1113901530114459569 : Int) * 1 < (0 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge70 : q11LiteralS005G032082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-1113901530114459569 : Int) * (470844197229 : Int) * (1312708614780406524305729388544 : Int) = (-524474071738897484250982334301 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-524474071738897484250982334301) (1312708614780406524305729388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 1312708614780406524305729388544 + (-524474071738897484250982334301 : Int) * 1) * (1312708614780406524305729388544 : Int) = (-524474071738897484250982334301 : Int) * 1 * 1312708614780406524305729388544 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS00.v.lo + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-524474071738897484250982334301) (1312708614780406524305729388544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-1113901530114459569 : Int) * (470844197227 : Int) * (1312708614780406524305729388544 : Int) = (-524474071736669681190753415163 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-524474071736669681190753415163) (1312708614780406524305729388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1312708614780406524305729388544 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 1312708614780406524305729388544 + (-524474071736669681190753415163 : Int) * 1) * (1312708614780406524305729388544 : Int) = (-524474071736669681190753415163 : Int) * 1 * 1312708614780406524305729388544 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS00.v.hi + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-524474071736669681190753415163) (1312708614780406524305729388544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (1193901530114459569 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 1193901530114459569 ≤ (429679234800000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (429679234800000000 : Int) * (470844197227 : Int) * (1281942006621490746392313856 : Int) = (197570287475114884667578125 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (197570287475114884667578125) (1281942006621490746392313856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 1281942006621490746392313856 + (197570287475114884667578125 : Int) * 1) * (1281942006621490746392313856 : Int) = (197570287475114884667578125 : Int) * 1 * 1281942006621490746392313856 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (197570287475114884667578125) (1281942006621490746392313856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (429679234800000000 : Int) * (470844197229 : Int) * (1281942006621490746392313856 : Int) = (197570287475954101923046875 : Int) * 1193901530114459569 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (197570287475954101923046875) (1281942006621490746392313856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1281942006621490746392313856 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 1281942006621490746392313856 + (197570287475954101923046875 : Int) * 1) * (1281942006621490746392313856 : Int) = (197570287475954101923046875 : Int) * 1 * 1281942006621490746392313856 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (197570287475954101923046875) (1281942006621490746392313856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (1312708614780406524305729388544 : Nat) := by decide +kernel
  have hInt116 : (-439294245388 : Int) * 1312708614780406524305729388544 ≤ (-524474071738897484250982334301 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-524474071738897484250982334301 : Int) * 1099511627776 < ((-439294245388 : Int) + 1) * 1312708614780406524305729388544 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS00.v.lo + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-439294245388) 1099511627776 := root129_rdn_cert (-439294245388 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (1312708614780406524305729388544 : Nat) := by decide +kernel
  have hInt120 : ((-439294245385 : Int) - 1) * 1312708614780406524305729388544 < (-524474071736669681190753415163 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-524474071736669681190753415163 : Int) * 1099511627776 ≤ (-439294245385 : Int) * 1312708614780406524305729388544 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS00.v.hi + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-439294245385) 1099511627776 := root129_rup_cert (-439294245385 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1281942006621490746392313856 : Nat) := by decide +kernel
  have hInt124 : (169454489563 : Int) * 1281942006621490746392313856 ≤ (197570287475114884667578125 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (197570287475114884667578125 : Int) * 1099511627776 < ((169454489563 : Int) + 1) * 1281942006621490746392313856 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (169454489563) 1099511627776 := root129_rdn_cert (169454489563 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1281942006621490746392313856 : Nat) := by decide +kernel
  have hInt128 : ((169454489565 : Int) - 1) * 1281942006621490746392313856 < (197570287475954101923046875 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (197570287475954101923046875 : Int) * 1099511627776 ≤ (169454489565 : Int) * 1281942006621490746392313856 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (169454489565) 1099511627776 := root129_rup_cert (169454489565 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-1113901530114459569 : Int) * 1193901530114459569 = (-1113901530114459569 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS00.c1 = q11LiteralS005G032082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (1056152373973020747037582132935665761 : Int) * 1425400863609647809117582132935665761 = (1056152373973020747037582132935665761 : Int) * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.c1) - q11LiteralS005G032082FS00.c0) = q11LiteralS005G032082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (429679234800000000 : Int) * 1193901530114459569 = (429679234800000000 : Int) * 1193901530114459569 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS00.s1 = q11LiteralS005G032082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-957240714204260288046915602400000000 : Int) * 1425400863609647809117582132935665761 = (-957240714204260288046915602400000000 : Int) * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS00.s1) - q11LiteralS005G032082FS00.s0) = q11LiteralS005G032082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-439294245388 : Int) * 274877906944 = (-109823561347 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS00.v.lo + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G032082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-439294245385 : Int) * 1099511627776 = (-439294245385 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS00.v.hi + (q11LiteralS005G032082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G032082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (169454489563 : Int) * 1099511627776 = (169454489563 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G032082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (169454489565 : Int) * 1099511627776 = (169454489565 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G032082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G032082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS02 : FS := ⟨((1056152373973020747037582132935665761 : Rat) / 1425400863609647809117582132935665761), ((-765143287803874682902158195172268116964431337732117009 : Rat) / 1701788272090030610567617330885947464884431337732117009), ((-957240714204260288046915602400000000 : Rat) / 1425400863609647809117582132935665761), ((1520078640120914617382404469549846225445119048400000000 : Rat) / 1701788272090030610567617330885947464884431337732117009), ⟨((-315315681947 : Rat) / 1099511627776), ((-157657840971 : Rat) / 549755813888)⟩, ⟨((-13820187607 : Rat) / 274877906944), ((-55280750423 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G032082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 2 = q11LiteralS005G032082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 1 q11LiteralS005G032082FS01 q11LiteralS005G032082FS02
    q11LiteralS005G032082FS01_exact ?_
  have hBridge1 : q11LiteralS005G032082FS02.c0 = N3.frac (1056152373973020747037582132935665761) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS02.c1 = N3.frac (-765143287803874682902158195172268116964431337732117009) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS02.s0 = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS02.s1 = N3.frac (1520078640120914617382404469549846225445119048400000000) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS02.v.lo = N3.frac (-315315681947) (1099511627776) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS02.v.hi = N3.frac (-157657840971) (549755813888) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS02.d.lo = N3.frac (-13820187607) (274877906944) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS02.d.hi = N3.frac (-55280750423) (1099511627776) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS01.c0 = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS01.c1 = N3.frac (1056152373973020747037582132935665761) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS01.s0 = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS01.s1 = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS01.v.lo = N3.frac (-109823561347) (274877906944) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS01.v.hi = N3.frac (-439294245385) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS01.d.lo = N3.frac (169454489563) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS01.d.hi = N3.frac (169454489565) (1099511627776) := by simp only [q11LiteralS005G032082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (1056152373973020747037582132935665761 : Int) * (1701788272090030610567617330885947464884431337732117009 : Int) = (-2352899490805133468740368955423362320968862675464234018 : Int) * 1193901530114459569 * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.c1) = N3.frac (-2352899490805133468740368955423362320968862675464234018) (1701788272090030610567617330885947464884431337732117009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2352899490805133468740368955423362320968862675464234018 : Int) * 1193901530114459569 - (-1113901530114459569 : Int) * 1701788272090030610567617330885947464884431337732117009) * (1701788272090030610567617330885947464884431337732117009 : Int) = (-765143287803874682902158195172268116964431337732117009 : Int) * 1701788272090030610567617330885947464884431337732117009 * 1193901530114459569 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.c1) - q11LiteralS005G032082FS01.c0) = N3.frac (-765143287803874682902158195172268116964431337732117009) (1701788272090030610567617330885947464884431337732117009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (-957240714204260288046915602400000000 : Int) * (1701788272090030610567617330885947464884431337732117009 : Int) = (2132543792479967253901543623655794967260158731200000000 : Int) * 1193901530114459569 * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.s1) = N3.frac (2132543792479967253901543623655794967260158731200000000) (1701788272090030610567617330885947464884431337732117009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2132543792479967253901543623655794967260158731200000000 : Int) * 1193901530114459569 - (429679234800000000 : Int) * 1701788272090030610567617330885947464884431337732117009) * (1701788272090030610567617330885947464884431337732117009 : Int) = (1520078640120914617382404469549846225445119048400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 * 1193901530114459569 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.s1) - q11LiteralS005G032082FS01.s0) = N3.frac (1520078640120914617382404469549846225445119048400000000) (1701788272090030610567617330885947464884431337732117009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-957240714204260288046915602400000000 : Int) * (1425400863609647809117582132935665761 : Int) = (-1914481428408520576093831204800000000 : Int) * 1 * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) = N3.frac (-1914481428408520576093831204800000000) (1425400863609647809117582132935665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (1425400863609647809117582132935665761 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 1425400863609647809117582132935665761 ≤ (1056152373973020747037582132935665761 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G032082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (195905602972595003207618108145683485295422472192 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1056152373973020747037582132935665761 : Int) * (20915442193 : Int) * (195905602972595003207618108145683485295422472192 : Int) = (22089893924832433176254225099905558612164853873 : Int) * 1425400863609647809117582132935665761 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (22089893924832433176254225099905558612164853873) (195905602972595003207618108145683485295422472192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (195905602972595003207618108145683485295422472192 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (391811205945190006415236216291366970590844944384 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-109823561347 : Int) * 195905602972595003207618108145683485295422472192 + (22089893924832433176254225099905558612164853873 : Int) * 274877906944) * (391811205945190006415236216291366970590844944384 : Int) = (-112362811339036069673180477112960080683141232321 : Int) * 274877906944 * 195905602972595003207618108145683485295422472192 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS01.v.lo + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-112362811339036069673180477112960080683141232321) (391811205945190006415236216291366970590844944384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1567244823780760025660944865165467882363379777536 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1056152373973020747037582132935665761 : Int) * (167323537545 : Int) * (1567244823780760025660944865165467882363379777536 : Int) = (176719151399715617784006821546282051030254496745 : Int) * 1425400863609647809117582132935665761 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (176719151399715617784006821546282051030254496745) (1567244823780760025660944865165467882363379777536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1567244823780760025660944865165467882363379777536 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (12244100185787187700476131759105217830963904512 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-439294245385 : Int) * 1567244823780760025660944865165467882363379777536 + (176719151399715617784006821546282051030254496745 : Int) * 1099511627776) * (12244100185787187700476131759105217830963904512 : Int) = (-3511337854303218154124374564667578079693923955 : Int) * 1099511627776 * 1567244823780760025660944865165467882363379777536 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS01.v.hi + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-3511337854303218154124374564667578079693923955) (12244100185787187700476131759105217830963904512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1425400863609647809117582132935665761 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-1914481428408520576093831204800000000 : Int) * 1 < (0 : Int) * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (382628130805849615639879117472038057217622016 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-1914481428408520576093831204800000000 : Int) * (167323537545 : Int) * (382628130805849615639879117472038057217622016 : Int) = (-78207471964237871633774705820128267630859375 : Int) * 1425400863609647809117582132935665761 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-78207471964237871633774705820128267630859375) (382628130805849615639879117472038057217622016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (382628130805849615639879117472038057217622016 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1567244823780760025660944865165467882363379777536 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((169454489563 : Int) * 382628130805849615639879117472038057217622016 + (-78207471964237871633774705820128267630859375 : Int) * 1099511627776) * (1567244823780760025660944865165467882363379777536 : Int) = (-78797229399886071035720057253903331968169047557 : Int) * 1099511627776 * 382628130805849615639879117472038057217622016 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-78797229399886071035720057253903331968169047557) (1567244823780760025660944865165467882363379777536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (47828516350731201954984889684004757152202752 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-1914481428408520576093831204800000000 : Int) * (20915442193 : Int) * (47828516350731201954984889684004757152202752 : Int) = (-9775933995471308617661519606419419952734375 : Int) * 1425400863609647809117582132935665761 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-9775933995471308617661519606419419952734375) (47828516350731201954984889684004757152202752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (47828516350731201954984889684004757152202752 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1567244823780760025660944865165467882363379777536 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((169454489565 : Int) * 47828516350731201954984889684004757152202752 + (-9775933995471308617661519606419419952734375 : Int) * 1099511627776) * (1567244823780760025660944865165467882363379777536 : Int) = (-78797229395120787880092241059574336497497716035 : Int) * 1099511627776 * 47828516350731201954984889684004757152202752 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-78797229395120787880092241059574336497497716035) (1567244823780760025660944865165467882363379777536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (391811205945190006415236216291366970590844944384 : Nat) := by decide +kernel
  have hInt116 : (-315315681947 : Int) * 391811205945190006415236216291366970590844944384 ≤ (-112362811339036069673180477112960080683141232321 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-112362811339036069673180477112960080683141232321 : Int) * 1099511627776 < ((-315315681947 : Int) + 1) * 391811205945190006415236216291366970590844944384 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS01.v.lo + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-315315681947) 1099511627776 := root129_rdn_cert (-315315681947 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (12244100185787187700476131759105217830963904512 : Nat) := by decide +kernel
  have hInt120 : ((-315315681942 : Int) - 1) * 12244100185787187700476131759105217830963904512 < (-3511337854303218154124374564667578079693923955 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-3511337854303218154124374564667578079693923955 : Int) * 1099511627776 ≤ (-315315681942 : Int) * 12244100185787187700476131759105217830963904512 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS01.v.hi + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-315315681942) 1099511627776 := root129_rup_cert (-315315681942 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1567244823780760025660944865165467882363379777536 : Nat) := by decide +kernel
  have hInt124 : (-55280750428 : Int) * 1567244823780760025660944865165467882363379777536 ≤ (-78797229399886071035720057253903331968169047557 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-78797229399886071035720057253903331968169047557 : Int) * 1099511627776 < ((-55280750428 : Int) + 1) * 1567244823780760025660944865165467882363379777536 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-55280750428) 1099511627776 := root129_rdn_cert (-55280750428 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1567244823780760025660944865165467882363379777536 : Nat) := by decide +kernel
  have hInt128 : ((-55280750423 : Int) - 1) * 1567244823780760025660944865165467882363379777536 < (-78797229395120787880092241059574336497497716035 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-78797229395120787880092241059574336497497716035 : Int) * 1099511627776 ≤ (-55280750423 : Int) * 1567244823780760025660944865165467882363379777536 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-55280750423) 1099511627776 := root129_rup_cert (-55280750423 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (1056152373973020747037582132935665761 : Int) * 1425400863609647809117582132935665761 = (1056152373973020747037582132935665761 : Int) * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS01.c1 = q11LiteralS005G032082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-765143287803874682902158195172268116964431337732117009 : Int) * 1701788272090030610567617330885947464884431337732117009 = (-765143287803874682902158195172268116964431337732117009 : Int) * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.c1) - q11LiteralS005G032082FS01.c0) = q11LiteralS005G032082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-957240714204260288046915602400000000 : Int) * 1425400863609647809117582132935665761 = (-957240714204260288046915602400000000 : Int) * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS01.s1 = q11LiteralS005G032082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1520078640120914617382404469549846225445119048400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 = (1520078640120914617382404469549846225445119048400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS01.s1) - q11LiteralS005G032082FS01.s0) = q11LiteralS005G032082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-315315681947 : Int) * 1099511627776 = (-315315681947 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS01.v.lo + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G032082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-315315681942 : Int) * 549755813888 = (-157657840971 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS01.v.hi + (q11LiteralS005G032082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G032082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-55280750428 : Int) * 274877906944 = (-13820187607 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G032082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-55280750423 : Int) * 1099511627776 = (-55280750423 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G032082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G032082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS03 : FS := ⟨((-765143287803874682902158195172268116964431337732117009 : Rat) / 1701788272090030610567617330885947464884431337732117009), ((199148052118565147885246975179142938639207669988526101391035320307709121 : Rat) / 2031767621979129795856192132681625258875279782285635872911035320307709121), ((1520078640120914617382404469549846225445119048400000000 : Rat) / 1701788272090030610567617330885947464884431337732117009), ((-2021984105540918769520462905271971264234105818039505615244738852800000000 : Rat) / 2031767621979129795856192132681625258875279782285635872911035320307709121), ⟨((-344336382447 : Rat) / 1099511627776), ((-43042047805 : Rat) / 137438953472)⟩, ⟨((117681938989 : Rat) / 1099511627776), ((58840969499 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G032082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 3 = q11LiteralS005G032082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 2 q11LiteralS005G032082FS02 q11LiteralS005G032082FS03
    q11LiteralS005G032082FS02_exact ?_
  have hBridge1 : q11LiteralS005G032082FS03.c0 = N3.frac (-765143287803874682902158195172268116964431337732117009) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS03.c1 = N3.frac (199148052118565147885246975179142938639207669988526101391035320307709121) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS03.s0 = N3.frac (1520078640120914617382404469549846225445119048400000000) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS03.s1 = N3.frac (-2021984105540918769520462905271971264234105818039505615244738852800000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS03.v.lo = N3.frac (-344336382447) (1099511627776) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS03.v.hi = N3.frac (-43042047805) (137438953472) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS03.d.lo = N3.frac (117681938989) (1099511627776) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS03.d.hi = N3.frac (58840969499) (549755813888) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS02.c0 = N3.frac (1056152373973020747037582132935665761) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS02.c1 = N3.frac (-765143287803874682902158195172268116964431337732117009) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS02.s0 = N3.frac (-957240714204260288046915602400000000) (1425400863609647809117582132935665761) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS02.s1 = N3.frac (1520078640120914617382404469549846225445119048400000000) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS02.v.lo = N3.frac (-315315681947) (1099511627776) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS02.v.hi = N3.frac (-157657840971) (549755813888) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS02.d.lo = N3.frac (-13820187607) (274877906944) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS02.d.hi = N3.frac (-55280750423) (1099511627776) := by simp only [q11LiteralS005G032082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (-765143287803874682902158195172268116964431337732117009 : Int) * (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) = (1704588558083088640316506613278841530492269424199884531422070640615418242 : Int) * 1193901530114459569 * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.c1) = N3.frac (1704588558083088640316506613278841530492269424199884531422070640615418242) (2031767621979129795856192132681625258875279782285635872911035320307709121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1704588558083088640316506613278841530492269424199884531422070640615418242 : Int) * 1425400863609647809117582132935665761 - (1056152373973020747037582132935665761 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121) * (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) = (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.c1) - q11LiteralS005G032082FS02.c0) = N3.frac (199148052118565147885246975179142938639207669988526101391035320307709121) (2031767621979129795856192132681625258875279782285635872911035320307709121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (1520078640120914617382404469549846225445119048400000000 : Int) * (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) = (-3386435846249987446591941857403604091112784124051258422867108279200000000 : Int) * 1193901530114459569 * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.s1) = N3.frac (-3386435846249987446591941857403604091112784124051258422867108279200000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1425400863609647809117582132935665761 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3386435846249987446591941857403604091112784124051258422867108279200000000 : Int) * 1425400863609647809117582132935665761 - (-957240714204260288046915602400000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121) * (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) = (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 1425400863609647809117582132935665761 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.s1) - q11LiteralS005G032082FS02.s0) = N3.frac (-2021984105540918769520462905271971264234105818039505615244738852800000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (1520078640120914617382404469549846225445119048400000000 : Int) * (1701788272090030610567617330885947464884431337732117009 : Int) = (4560235920362743852147213408649538676335357145200000000 : Int) * 1 * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) = N3.frac (4560235920362743852147213408649538676335357145200000000) (1701788272090030610567617330885947464884431337732117009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1701788272090030610567617330885947464884431337732117009 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-765143287803874682902158195172268116964431337732117009 : Int) * 1 < (0 : Int) * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge70 : q11LiteralS005G032082FS02.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (143933537936601226634374467599713576716853976913072706215391264768 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-765143287803874682902158195172268116964431337732117009 : Int) * (64546194869 : Int) * (143933537936601226634374467599713576716853976913072706215391264768 : Int) = (-3799006750561249718142945025096504069407836143617505921755648217 : Int) * 1701788272090030610567617330885947464884431337732117009 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-3799006750561249718142945025096504069407836143617505921755648217) (143933537936601226634374467599713576716853976913072706215391264768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (143933537936601226634374467599713576716853976913072706215391264768 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8995846121037576664648404224982098544803373557067044138461954048 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-315315681947 : Int) * 143933537936601226634374467599713576716853976913072706215391264768 + (-3799006750561249718142945025096504069407836143617505921755648217 : Int) * 1099511627776) * (8995846121037576664648404224982098544803373557067044138461954048 : Int) = (-2817248160099860746572554465237947228228616214746766942690655593 : Int) * 1099511627776 * 143933537936601226634374467599713576716853976913072706215391264768 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS02.v.lo + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-2817248160099860746572554465237947228228616214746766942690655593) (8995846121037576664648404224982098544803373557067044138461954048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (467783998293953986561717019699069124329775424967486295200021610496 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-765143287803874682902158195172268116964431337732117009 : Int) * (16136548717 : Int) * (467783998293953986561717019699069124329775424967486295200021610496 : Int) = (-12346771939132775762013602660838098676782400437515786411272827453 : Int) * 1701788272090030610567617330885947464884431337732117009 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-12346771939132775762013602660838098676782400437515786411272827453) (467783998293953986561717019699069124329775424967486295200021610496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (467783998293953986561717019699069124329775424967486295200021610496 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (935567996587907973123434039398138248659550849934972590400043220992 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-157657840971 : Int) * 467783998293953986561717019699069124329775424967486295200021610496 + (-12346771939132775762013602660838098676782400437515786411272827453 : Int) * 549755813888) * (935567996587907973123434039398138248659550849934972590400043220992 : Int) = (-292993808645748475319418650516876389310975083612970468026631830645 : Int) * 549755813888 * 467783998293953986561717019699069124329775424967486295200021610496 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS02.v.hi + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-292993808645748475319418650516876389310975083612970468026631830645) (935567996587907973123434039398138248659550849934972590400043220992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (1701788272090030610567617330885947464884431337732117009 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 1701788272090030610567617330885947464884431337732117009 ≤ (4560235920362743852147213408649538676335357145200000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (456820310833939440001676777049872191728296313444810835156271104 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (4560235920362743852147213408649538676335357145200000000 : Int) * (16136548717 : Int) * (456820310833939440001676777049872191728296313444810835156271104 : Int) = (71861786220651121564419681859832919951426939065540862019921875 : Int) * 1701788272090030610567617330885947464884431337732117009 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (71861786220651121564419681859832919951426939065540862019921875) (456820310833939440001676777049872191728296313444810835156271104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (456820310833939440001676777049872191728296313444810835156271104 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (467783998293953986561717019699069124329775424967486295200021610496 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-13820187607 : Int) * 456820310833939440001676777049872191728296313444810835156271104 + (71861786220651121564419681859832919951426939065540862019921875 : Int) * 274877906944) * (467783998293953986561717019699069124329775424967486295200021610496 : Int) = (50067435902270163449548525952640520545612299942146007734744292537 : Int) * 274877906944 * 456820310833939440001676777049872191728296313444810835156271104 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (50067435902270163449548525952640520545612299942146007734744292537) (467783998293953986561717019699069124329775424967486295200021610496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (140560095641212135385131316015345289762552711829172564663468032 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (4560235920362743852147213408649538676335357145200000000 : Int) * (64546194869 : Int) * (140560095641212135385131316015345289762552711829172564663468032 : Int) = (22111318837465987819127536114034168684622467028905553483984375 : Int) * 1701788272090030610567617330885947464884431337732117009 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (22111318837465987819127536114034168684622467028905553483984375) (140560095641212135385131316015345289762552711829172564663468032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (140560095641212135385131316015345289762552711829172564663468032 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (143933537936601226634374467599713576716853976913072706215391264768 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-55280750423 : Int) * 140560095641212135385131316015345289762552711829172564663468032 + (22111318837465987819127536114034168684622467028905553483984375 : Int) * 1099511627776) * (143933537936601226634374467599713576716853976913072706215391264768 : Int) = (15405364894011525467615923131965183249656036597641657290218288861 : Int) * 1099511627776 * 140560095641212135385131316015345289762552711829172564663468032 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (15405364894011525467615923131965183249656036597641657290218288861) (143933537936601226634374467599713576716853976913072706215391264768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (8995846121037576664648404224982098544803373557067044138461954048 : Nat) := by decide +kernel
  have hInt116 : (-344336382447 : Int) * 8995846121037576664648404224982098544803373557067044138461954048 ≤ (-2817248160099860746572554465237947228228616214746766942690655593 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-2817248160099860746572554465237947228228616214746766942690655593 : Int) * 1099511627776 < ((-344336382447 : Int) + 1) * 8995846121037576664648404224982098544803373557067044138461954048 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS02.v.lo + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-344336382447) 1099511627776 := root129_rdn_cert (-344336382447 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (935567996587907973123434039398138248659550849934972590400043220992 : Nat) := by decide +kernel
  have hInt120 : ((-344336382440 : Int) - 1) * 935567996587907973123434039398138248659550849934972590400043220992 < (-292993808645748475319418650516876389310975083612970468026631830645 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-292993808645748475319418650516876389310975083612970468026631830645 : Int) * 1099511627776 ≤ (-344336382440 : Int) * 935567996587907973123434039398138248659550849934972590400043220992 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS02.v.hi + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-344336382440) 1099511627776 := root129_rup_cert (-344336382440 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (467783998293953986561717019699069124329775424967486295200021610496 : Nat) := by decide +kernel
  have hInt124 : (117681938989 : Int) * 467783998293953986561717019699069124329775424967486295200021610496 ≤ (50067435902270163449548525952640520545612299942146007734744292537 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (50067435902270163449548525952640520545612299942146007734744292537 : Int) * 1099511627776 < ((117681938989 : Int) + 1) * 467783998293953986561717019699069124329775424967486295200021610496 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (117681938989) 1099511627776 := root129_rdn_cert (117681938989 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (143933537936601226634374467599713576716853976913072706215391264768 : Nat) := by decide +kernel
  have hInt128 : ((117681938998 : Int) - 1) * 143933537936601226634374467599713576716853976913072706215391264768 < (15405364894011525467615923131965183249656036597641657290218288861 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (15405364894011525467615923131965183249656036597641657290218288861 : Int) * 1099511627776 ≤ (117681938998 : Int) * 143933537936601226634374467599713576716853976913072706215391264768 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (117681938998) 1099511627776 := root129_rup_cert (117681938998 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-765143287803874682902158195172268116964431337732117009 : Int) * 1701788272090030610567617330885947464884431337732117009 = (-765143287803874682902158195172268116964431337732117009 : Int) * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS02.c1 = q11LiteralS005G032082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 = (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.c1) - q11LiteralS005G032082FS02.c0) = q11LiteralS005G032082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1520078640120914617382404469549846225445119048400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 = (1520078640120914617382404469549846225445119048400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS02.s1 = q11LiteralS005G032082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 = (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS02.s1) - q11LiteralS005G032082FS02.s0) = q11LiteralS005G032082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-344336382447 : Int) * 1099511627776 = (-344336382447 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS02.v.lo + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G032082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-344336382440 : Int) * 137438953472 = (-43042047805 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS02.v.hi + (q11LiteralS005G032082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G032082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (117681938989 : Int) * 1099511627776 = (117681938989 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G032082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (117681938998 : Int) * 549755813888 = (58840969499 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G032082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G032082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS04 : FS := ⟨((199148052118565147885246975179142938639207669988526101391035320307709121 : Rat) / 2031767621979129795856192132681625258875279782285635872911035320307709121), ((646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Rat) / 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849), ((-2021984105540918769520462905271971264234105818039505615244738852800000000 : Rat) / 2031767621979129795856192132681625258875279782285635872911035320307709121), ((2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Rat) / 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849), ⟨((-171357003629 : Rat) / 549755813888), ((-171357003625 : Rat) / 549755813888)⟩, ⟨((51792932049 : Rat) / 1099511627776), ((51792932063 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G032082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 4 = q11LiteralS005G032082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 3 q11LiteralS005G032082FS03 q11LiteralS005G032082FS04
    q11LiteralS005G032082FS03_exact ?_
  have hBridge1 : q11LiteralS005G032082FS04.c0 = N3.frac (199148052118565147885246975179142938639207669988526101391035320307709121) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS04.c1 = N3.frac (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS04.s0 = N3.frac (-2021984105540918769520462905271971264234105818039505615244738852800000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS04.s1 = N3.frac (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS04.v.lo = N3.frac (-171357003629) (549755813888) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS04.v.hi = N3.frac (-171357003625) (549755813888) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS04.d.lo = N3.frac (51792932049) (1099511627776) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS04.d.hi = N3.frac (51792932063) (1099511627776) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS03.c0 = N3.frac (-765143287803874682902158195172268116964431337732117009) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS03.c1 = N3.frac (199148052118565147885246975179142938639207669988526101391035320307709121) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS03.s0 = N3.frac (1520078640120914617382404469549846225445119048400000000) (1701788272090030610567617330885947464884431337732117009) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS03.s1 = N3.frac (-2021984105540918769520462905271971264234105818039505615244738852800000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS03.v.lo = N3.frac (-344336382447) (1099511627776) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS03.v.hi = N3.frac (-43042047805) (137438953472) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS03.d.lo = N3.frac (117681938989) (1099511627776) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS03.d.hi = N3.frac (58840969499) (549755813888) := by simp only [q11LiteralS005G032082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) = (-443662639948367719693466747610571947352935880267982926385580608170530927806104926734057698 : Int) * 1193901530114459569 * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.c1) = N3.frac (-443662639948367719693466747610571947352935880267982926385580608170530927806104926734057698) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-443662639948367719693466747610571947352935880267982926385580608170530927806104926734057698 : Int) * 1701788272090030610567617330885947464884431337732117009 - (-765143287803874682902158195172268116964431337732117009 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) * (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) = (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.c1) - q11LiteralS005G032082FS03.c0) = N3.frac (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) = (4504582378058292648439250141428032756328644815161455544595800340556714845218084886400000000 : Int) * 1193901530114459569 * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.s1) = N3.frac (4504582378058292648439250141428032756328644815161455544595800340556714845218084886400000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1701788272090030610567617330885947464884431337732117009 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4504582378058292648439250141428032756328644815161455544595800340556714845218084886400000000 : Int) * 1701788272090030610567617330885947464884431337732117009 - (1520078640120914617382404469549846225445119048400000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) * (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) = (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 1701788272090030610567617330885947464884431337732117009 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.s1) - q11LiteralS005G032082FS03.s0) = N3.frac (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) = (-8087936422163675078081851621087885056936423272158022460978955411200000000 : Int) * 1 * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) = N3.frac (-8087936422163675078081851621087885056936423272158022460978955411200000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 ≤ (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G032082FS03.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (558488031326211409135456097853444689087799066097075597101907777166239701208058036224 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * (4137988479 : Int) * (558488031326211409135456097853444689087799066097075597101907777166239701208058036224 : Int) = (824072345281914123960083197360892441183245276100955069746890029315375077581216959 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (824072345281914123960083197360892441183245276100955069746890029315375077581216959) (558488031326211409135456097853444689087799066097075597101907777166239701208058036224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (558488031326211409135456097853444689087799066097075597101907777166239701208058036224 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-344336382447 : Int) * 558488031326211409135456097853444689087799066097075597101907777166239701208058036224 + (824072345281914123960083197360892441183245276100955069746890029315375077581216959 : Int) * 1099511627776) * (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) = (-696315223544109703942350477222729113064880739082829789450289385142938973300761331251 : Int) * 1099511627776 * 558488031326211409135456097853444689087799066097075597101907777166239701208058036224 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS03.v.lo + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-696315223544109703942350477222729113064880739082829789450289385142938973300761331251) (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * (16551953917 : Int) * (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) = (3296289381326804547958897937328816739912124043043027948976086218652535630632576957 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (3296289381326804547958897937328816739912124043043027948976086218652535630632576957) (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-43042047805 : Int) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 + (3296289381326804547958897937328816739912124043043027948976086218652535630632576957 : Int) * 137438953472) * (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) = (-696315223529688182536378003503850521160930219332063623304301407931170690738299658283 : Int) * 137438953472 * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS03.v.hi + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-696315223529688182536378003503850521160930219332063623304301407931170690738299658283) (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-8087936422163675078081851621087885056936423272158022460978955411200000000 : Int) * 1 < (0 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (136349617023000832308460961390001144796825943871356346948707953409726489552748544 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-8087936422163675078081851621087885056936423272158022460978955411200000000 : Int) * (16551953917 : Int) * (136349617023000832308460961390001144796825943871356346948707953409726489552748544 : Int) = (-8170846615190369099351329637834376151697058056614131891844152873106700785546875 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-8170846615190369099351329637834376151697058056614131891844152873106700785546875) (136349617023000832308460961390001144796825943871356346948707953409726489552748544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (136349617023000832308460961390001144796825943871356346948707953409726489552748544 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((117681938989 : Int) * 136349617023000832308460961390001144796825943871356346948707953409726489552748544 + (-8170846615190369099351329637834376151697058056614131891844152873106700785546875 : Int) * 1099511627776) * (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Int) = (105231202386294560743488242789822397806917406899677466851011615716295711813480818669 : Int) * 1099511627776 * 136349617023000832308460961390001144796825943871356346948707953409726489552748544 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (105231202386294560743488242789822397806917406899677466851011615716295711813480818669) (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (34087404255750208077115240347500286199206485967839086737176988352431622388187136 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-8087936422163675078081851621087885056936423272158022460978955411200000000 : Int) * (4137988479 : Int) * (34087404255750208077115240347500286199206485967839086737176988352431622388187136 : Int) = (-2042711653674180159021125941592354846928660799295494287777962924377460178515625 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-2042711653674180159021125941592354846928660799295494287777962924377460178515625) (34087404255750208077115240347500286199206485967839086737176988352431622388187136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (34087404255750208077115240347500286199206485967839086737176988352431622388187136 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1116976062652422818270912195706889378175598132194151194203815554332479402416116072448 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((58840969499 : Int) * 34087404255750208077115240347500286199206485967839086737176988352431622388187136 + (-2042711653674180159021125941592354846928660799295494287777962924377460178515625 : Int) * 549755813888) * (1116976062652422818270912195706889378175598132194151194203815554332479402416116072448 : Int) = (52615601206334202881732043015304989311069959643245704081870180516736992553725100379 : Int) * 549755813888 * 34087404255750208077115240347500286199206485967839086737176988352431622388187136 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (52615601206334202881732043015304989311069959643245704081870180516736992553725100379) (1116976062652422818270912195706889378175598132194151194203815554332479402416116072448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Nat) := by decide +kernel
  have hInt116 : (-342714007258 : Int) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 ≤ (-696315223544109703942350477222729113064880739082829789450289385142938973300761331251 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-696315223544109703942350477222729113064880739082829789450289385142938973300761331251 : Int) * 1099511627776 < ((-342714007258 : Int) + 1) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS03.v.lo + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-342714007258) 1099511627776 := root129_rdn_cert (-342714007258 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Nat) := by decide +kernel
  have hInt120 : ((-342714007250 : Int) - 1) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 < (-696315223529688182536378003503850521160930219332063623304301407931170690738299658283 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-696315223529688182536378003503850521160930219332063623304301407931170690738299658283 : Int) * 1099511627776 ≤ (-342714007250 : Int) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS03.v.hi + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-342714007250) 1099511627776 := root129_rup_cert (-342714007250 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 : Nat) := by decide +kernel
  have hInt124 : (51792932049 : Int) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 ≤ (105231202386294560743488242789822397806917406899677466851011615716295711813480818669 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (105231202386294560743488242789822397806917406899677466851011615716295711813480818669 : Int) * 1099511627776 < ((51792932049 : Int) + 1) * 2233952125304845636541824391413778756351196264388302388407631108664958804832232144896 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (51792932049) 1099511627776 := root129_rdn_cert (51792932049 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1116976062652422818270912195706889378175598132194151194203815554332479402416116072448 : Nat) := by decide +kernel
  have hInt128 : ((51792932063 : Int) - 1) * 1116976062652422818270912195706889378175598132194151194203815554332479402416116072448 < (52615601206334202881732043015304989311069959643245704081870180516736992553725100379 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (52615601206334202881732043015304989311069959643245704081870180516736992553725100379 : Int) * 1099511627776 ≤ (51792932063 : Int) * 1116976062652422818270912195706889378175598132194151194203815554332479402416116072448 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (51792932063) 1099511627776 := root129_rup_cert (51792932063 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 = (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS03.c1 = q11LiteralS005G032082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 = (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.c1) - q11LiteralS005G032082FS03.c0) = q11LiteralS005G032082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 = (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS03.s1 = q11LiteralS005G032082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 = (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS03.s1) - q11LiteralS005G032082FS03.s0) = q11LiteralS005G032082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-342714007258 : Int) * 549755813888 = (-171357003629 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS03.v.lo + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G032082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-342714007250 : Int) * 549755813888 = (-171357003625 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS03.v.hi + (q11LiteralS005G032082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G032082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (51792932049 : Int) * 1099511627776 = (51792932049 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G032082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (51792932063 : Int) * 1099511627776 = (51792932063 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G032082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G032082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS05 : FS := ⟨((646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Rat) / 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849), ((-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Rat) / 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081), ((2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Rat) / 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849), ((-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Rat) / 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081), ⟨((-343724981491 : Rat) / 1099511627776), ((-343724981481 : Rat) / 1099511627776)⟩, ⟨((4190871843 : Rat) / 137438953472), ((8381743691 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G032082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 5 = q11LiteralS005G032082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 4 q11LiteralS005G032082FS04 q11LiteralS005G032082FS05
    q11LiteralS005G032082FS04_exact ?_
  have hBridge1 : q11LiteralS005G032082FS05.c0 = N3.frac (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS05.c1 = N3.frac (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS05.s0 = N3.frac (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS05.s1 = N3.frac (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS05.v.lo = N3.frac (-343724981491) (1099511627776) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS05.v.hi = N3.frac (-343724981481) (1099511627776) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS05.d.lo = N3.frac (4190871843) (137438953472) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS05.d.hi = N3.frac (8381743691) (274877906944) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS04.c0 = N3.frac (199148052118565147885246975179142938639207669988526101391035320307709121) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS04.c1 = N3.frac (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS04.s0 = N3.frac (-2021984105540918769520462905271971264234105818039505615244738852800000000) (2031767621979129795856192132681625258875279782285635872911035320307709121) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS04.s1 = N3.frac (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS04.v.lo = N3.frac (-171357003629) (549755813888) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS04.v.hi = N3.frac (-171357003625) (549755813888) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS04.d.lo = N3.frac (51792932049) (1099511627776) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS04.d.hi = N3.frac (51792932063) (1099511627776) := by simp only [q11LiteralS005G032082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) = (-1441329015804544136456786322437421941629774389539650933401256225991051455073610483382335268326765238265787838 : Int) * 1193901530114459569 * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.c1) = N3.frac (-1441329015804544136456786322437421941629774389539650933401256225991051455073610483382335268326765238265787838) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1441329015804544136456786322437421941629774389539650933401256225991051455073610483382335268326765238265787838 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 - (199148052118565147885246975179142938639207669988526101391035320307709121 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) * (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) = (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.c1) - q11LiteralS005G032082FS04.c0) = N3.frac (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) = (-5208293827088125721108689760678182448764591690809182558798531103440173661021773947557999873878447452000000000 : Int) * 1193901530114459569 * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.s1) = N3.frac (-5208293827088125721108689760678182448764591690809182558798531103440173661021773947557999873878447452000000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2031767621979129795856192132681625258875279782285635872911035320307709121 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5208293827088125721108689760678182448764591690809182558798531103440173661021773947557999873878447452000000000 : Int) * 2031767621979129795856192132681625258875279782285635872911035320307709121 - (-2021984105540918769520462905271971264234105818039505615244738852800000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) * (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) = (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 2031767621979129795856192132681625258875279782285635872911035320307709121 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.s1) - q11LiteralS005G032082FS04.s0) = N3.frac (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) = (11689304858376809579184534146090025544793202562498442961617137211439733891306515270000000000 : Int) * 1 * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) = N3.frac (11689304858376809579184534146090025544793202562498442961617137211439733891306515270000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 ≤ (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G032082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * (-3790498219 : Int) * (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) = (-2452351002174652423655026296350400102050006001699925704444977201017111046210426368303714404543880069 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-2452351002174652423655026296350400102050006001699925704444977201017111046210426368303714404543880069) (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-171357003629 : Int) * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 + (-2452351002174652423655026296350400102050006001699925704444977201017111046210426368303714404543880069 : Int) * 549755813888) * (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) = (-833784161835168782645786954631691810014194145731419616546702817973795593036473533603506418478625266111 : Int) * 549755813888 * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS04.v.lo + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-833784161835168782645786954631691810014194145731419616546702817973795593036473533603506418478625266111) (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * (-1895249109 : Int) * (102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224 : Int) = (-94321192366449198476254836123870131222163326025872863408520225203124567126875307491029494919650343 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-94321192366449198476254836123870131222163326025872863408520225203124567126875307491029494919650343) (102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-171357003625 : Int) * 102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224 + (-94321192366449198476254836123870131222163326025872863408520225203124567126875307491029494919650343 : Int) * 549755813888) * (25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056 : Int) = (-8017155402068422746161263024743005584221441164527175069904665793398558980941652560406394723414000617 : Int) * 549755813888 * 102581494638611696896543641348859122715542263634492025872262314781903793364806026973475711518951604224 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS04.v.hi + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-8017155402068422746161263024743005584221441164527175069904665793398558980941652560406394723414000617) (25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 ≤ (11689304858376809579184534146090025544793202562498442961617137211439733891306515270000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (11689304858376809579184534146090025544793202562498442961617137211439733891306515270000000000 : Int) * (-3790498219 : Int) * (2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576 : Int) = (-43269813717798187442188589993260671524612440465289633043244964804532165762530552455108695439453125 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-43269813717798187442188589993260671524612440465289633043244964804532165762530552455108695439453125) (2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((51792932049 : Int) * 2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576 + (-43269813717798187442188589993260671524612440465289633043244964804532165762530552455108695439453125 : Int) * 1099511627776) * (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Int) = (81327404295641495876465796918623909051290274640246838174522982668931997986968278588259282793279681601 : Int) * 1099511627776 * 2604608262308500116513803393623376162699315287594524094412910336259276003403278028623406737785880576 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (81327404295641495876465796918623909051290274640246838174522982668931997986968278588259282793279681601) (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (11689304858376809579184534146090025544793202562498442961617137211439733891306515270000000000 : Int) * (-1895249109 : Int) * (100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176 : Int) = (-1664223604091648102554999495714933649906592303623173890992503042301074238633997589495372177734375 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-1664223604091648102554999495714933649906592303623173890992503042301074238633997589495372177734375) (100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((51792932063 : Int) * 100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176 + (-1664223604091648102554999495714933649906592303623173890992503042301074238633997589495372177734375 : Int) * 1099511627776) * (205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448 : Int) = (6255954180099309796376400432697306552764514161713911713339318679316608611866193126003733273109083499 : Int) * 1099511627776 * 100177240858019235250530899754745237026896741830558619015881166779202923207818385716284874530226176 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (6255954180099309796376400432697306552764514161713911713339318679316608611866193126003733273109083499) (205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Nat) := by decide +kernel
  have hInt116 : (-343724981491 : Int) * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 ≤ (-833784161835168782645786954631691810014194145731419616546702817973795593036473533603506418478625266111 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-833784161835168782645786954631691810014194145731419616546702817973795593036473533603506418478625266111 : Int) * 1099511627776 < ((-343724981491 : Int) + 1) * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS04.v.lo + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-343724981491) 1099511627776 := root129_rdn_cert (-343724981491 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056 : Nat) := by decide +kernel
  have hInt120 : ((-343724981481 : Int) - 1) * 25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056 < (-8017155402068422746161263024743005584221441164527175069904665793398558980941652560406394723414000617 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-8017155402068422746161263024743005584221441164527175069904665793398558980941652560406394723414000617 : Int) * 1099511627776 ≤ (-343724981481 : Int) * 25645373659652924224135910337214780678885565908623006468065578695475948341201506743368927879737901056 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS04.v.hi + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-343724981481) 1099511627776 := root129_rup_cert (-343724981481 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 : Nat) := by decide +kernel
  have hInt124 : (33526974744 : Int) * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 ≤ (81327404295641495876465796918623909051290274640246838174522982668931997986968278588259282793279681601 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (81327404295641495876465796918623909051290274640246838174522982668931997986968278588259282793279681601 : Int) * 1099511627776 < ((33526974744 : Int) + 1) * 2667118860603904119310134675070337190604098854496792672678820184329498627484956701310368499492741709824 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (33526974744) 1099511627776 := root129_rdn_cert (33526974744 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448 : Nat) := by decide +kernel
  have hInt128 : ((33526974764 : Int) - 1) * 205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448 < (6255954180099309796376400432697306552764514161713911713339318679316608611866193126003733273109083499 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (6255954180099309796376400432697306552764514161713911713339318679316608611866193126003733273109083499 : Int) * 1099511627776 ≤ (33526974764 : Int) * 205162989277223393793087282697718245431084527268984051744524629563807586729612053946951423037903208448 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (33526974764) 1099511627776 := root129_rup_cert (33526974764 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 = (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS04.c1 = q11LiteralS005G032082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 = (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.c1) - q11LiteralS005G032082FS04.c0) = q11LiteralS005G032082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 = (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS04.s1 = q11LiteralS005G032082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 = (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS04.s1) - q11LiteralS005G032082FS04.s0) = q11LiteralS005G032082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-343724981491 : Int) * 1099511627776 = (-343724981491 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS04.v.lo + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G032082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-343724981481 : Int) * 1099511627776 = (-343724981481 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS04.v.hi + (q11LiteralS005G032082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G032082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (33526974744 : Int) * 137438953472 = (4190871843 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G032082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (33526974764 : Int) * 274877906944 = (8381743691 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G032082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G032082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS06 : FS := ⟨((-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Rat) / 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081), ((2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Rat) / 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089), ((-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Rat) / 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081), ((1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Rat) / 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089), ⟨((-84646856557 : Rat) / 274877906944), ((-338587426217 : Rat) / 1099511627776)⟩, ⟨((4693132685 : Rat) / 68719476736), ((37545061493 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G032082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 6 = q11LiteralS005G032082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 5 q11LiteralS005G032082FS05 q11LiteralS005G032082FS06
    q11LiteralS005G032082FS05_exact ?_
  have hBridge1 : q11LiteralS005G032082FS06.c0 = N3.frac (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS06.c1 = N3.frac (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS06.s0 = N3.frac (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS06.s1 = N3.frac (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS06.v.lo = N3.frac (-84646856557) (274877906944) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS06.v.hi = N3.frac (-338587426217) (1099511627776) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS06.d.lo = N3.frac (4693132685) (68719476736) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS06.d.hi = N3.frac (37545061493) (549755813888) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS05.c0 = N3.frac (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS05.c1 = N3.frac (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS05.s0 = N3.frac (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000) (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS05.s1 = N3.frac (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS05.v.lo = N3.frac (-343724981491) (1099511627776) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS05.v.hi = N3.frac (-343724981481) (1099511627776) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS05.d.lo = N3.frac (4190871843) (137438953472) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS05.d.hi = N3.frac (8381743691) (274877906944) := by simp only [q11LiteralS005G032082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) = (3843394302339839164500105397545235143268218694014448059253592820191186940047673743393467863990555905268626249339676523382921822 : Int) * 1193901530114459569 * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.c1) = N3.frac (3843394302339839164500105397545235143268218694014448059253592820191186940047673743393467863990555905268626249339676523382921822) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3843394302339839164500105397545235143268218694014448059253592820191186940047673743393467863990555905268626249339676523382921822 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 - (646973263272400557129776690273759525027231255823451345735872300911668373536947536632971151 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) * (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) = (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.c1) - q11LiteralS005G032082FS05.c0) = N3.frac (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) = (5182217314673224121333611485478658568695751480412560800363041518254423871547256527851720234974229754936299616494081825600000000 : Int) * 1193901530114459569 * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.s1) = N3.frac (5182217314673224121333611485478658568695751480412560800363041518254423871547256527851720234974229754936299616494081825600000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5182217314673224121333611485478658568695751480412560800363041518254423871547256527851720234974229754936299616494081825600000000 : Int) * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 - (2337860971675361915836906829218005108958640512499688592323427442287946778261303054000000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) * (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) = (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 2425730472717899937661181570611313136945772252599265514326198339703749868463052463367028849 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.s1) - q11LiteralS005G032082FS05.s0) = N3.frac (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) = (-13956935621070713071246372486604313774896302021438365967610674191323074928269024720264799545962410827200000000 : Int) * 1 * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) = N3.frac (-13956935621070713071246372486604313774896302021438365967610674191323074928269024720264799545962410827200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 1 < (0 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge70 : q11LiteralS005G032082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * (-8624410377 : Int) * (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Int) = (14878788118998429295693649487337852450831979690856493148227304212336644811567033493147711945304389632271169057063797463 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (14878788118998429295693649487337852450831979690856493148227304212336644811567033493147711945304389632271169057063797463) (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-343724981491 : Int) * 3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 + (14878788118998429295693649487337852450831979690856493148227304212336644811567033493147711945304389632271169057063797463 : Int) * 1099511627776) * (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Int) = (-245144349620883790158602178851536828368331681613247119257924542403093773732783517209981830130264942690760941541348687327 : Int) * 1099511627776 * 3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS05.v.lo + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-245144349620883790158602178851536828368331681613247119257924542403093773732783517209981830130264942690760941541348687327) (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * (-4312205189 : Int) * (1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928 : Int) = (7439394060361812058487087768788054870013988689635609811628137854312546191039082676815479578844590172817275838098345691 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (7439394060361812058487087768788054870013988689635609811628137854312546191039082676815479578844590172817275838098345691) (1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-343724981481 : Int) * 1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928 + (7439394060361812058487087768788054870013988689635609811628137854312546191039082676815479578844590172817275838098345691 : Int) * 1099511627776) * (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Int) = (-980577398452849132582896468772128592342025973763458040680782591687737085587201869958780634487552456332114209737590794579 : Int) * 1099511627776 * 1592138644336067563637083139143045510859320543088092078261564608931523134607022412283110827211917532468402782727389052928 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS05.v.hi + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-980577398452849132582896468772128592342025973763458040680782591687737085587201869958780634487552456332114209737590794579) (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-13956935621070713071246372486604313774896302021438365967610674191323074928269024720264799545962410827200000000 : Int) * 1 < (0 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge94 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-13956935621070713071246372486604313774896302021438365967610674191323074928269024720264799545962410827200000000 : Int) * (-8624410377 : Int) * (777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936 : Int) = (29387290137080858804308289843036508108686452454252714823482701267483596379617164903594057468755640720224812952734375 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (29387290137080858804308289843036508108686452454252714823482701267483596379617164903594057468755640720224812952734375) (777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((4190871843 : Int) * 777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936 + (29387290137080858804308289843036508108686452454252714823482701267483596379617164903594057468755640720224812952734375 : Int) * 137438953472) * (398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232 : Int) = (27183406603625085123806751240570333710706389866958410343762440588713550902355418924139707254107664279155466031556977283 : Int) * 137438953472 * 777411447429720490057169501534690190849277608929732460088654594204845280569835162247612708599569107650587296253607936 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (27183406603625085123806751240570333710706389866958410343762440588713550902355418924139707254107664279155466031556977283) (398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-13956935621070713071246372486604313774896302021438365967610674191323074928269024720264799545962410827200000000 : Int) * (-4312205189 : Int) * (388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968 : Int) = (14693645070244156894960628450723133508274416873476003654592713666897398066679074996751743666050769523437896079296875 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 * 549755813888 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (14693645070244156894960628450723133508274416873476003654592713666897398066679074996751743666050769523437896079296875) (388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((8381743691 : Int) * 388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968 + (14693645070244156894960628450723133508274416873476003654592713666897398066679074996751743666050769523437896079296875 : Int) * 274877906944) * (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Int) = (54366813225219820767997041040842492464116235678198751130827775883504551239252140090678390098842790303584621674249484971 : Int) * 274877906944 * 388705723714860245028584750767345095424638804464866230044327297102422640284917581123806354299784553825293648126803968 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (54366813225219820767997041040842492464116235678198751130827775883504551239252140090678390098842790303584621674249484971) (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Nat) := by decide +kernel
  have hInt116 : (-338587426228 : Int) * 796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 ≤ (-245144349620883790158602178851536828368331681613247119257924542403093773732783517209981830130264942690760941541348687327 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-245144349620883790158602178851536828368331681613247119257924542403093773732783517209981830130264942690760941541348687327 : Int) * 1099511627776 < ((-338587426228 : Int) + 1) * 796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS05.v.lo + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-338587426228) 1099511627776 := root129_rdn_cert (-338587426228 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 : Nat) := by decide +kernel
  have hInt120 : ((-338587426217 : Int) - 1) * 3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 < (-980577398452849132582896468772128592342025973763458040680782591687737085587201869958780634487552456332114209737590794579 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-980577398452849132582896468772128592342025973763458040680782591687737085587201869958780634487552456332114209737590794579 : Int) * 1099511627776 ≤ (-338587426217 : Int) * 3184277288672135127274166278286091021718641086176184156523129217863046269214044824566221654423835064936805565454778105856 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS05.v.hi + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-338587426217) 1099511627776 := root129_rup_cert (-338587426217 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232 : Nat) := by decide +kernel
  have hInt124 : (75090122960 : Int) * 398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232 ≤ (27183406603625085123806751240570333710706389866958410343762440588713550902355418924139707254107664279155466031556977283 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (27183406603625085123806751240570333710706389866958410343762440588713550902355418924139707254107664279155466031556977283 : Int) * 1099511627776 < ((75090122960 : Int) + 1) * 398034661084016890909270784785761377714830135772023019565391152232880783651755603070777706802979383117100695681847263232 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (75090122960) 1099511627776 := root129_rdn_cert (75090122960 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 : Nat) := by decide +kernel
  have hInt128 : ((75090122986 : Int) - 1) * 796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 < (54366813225219820767997041040842492464116235678198751130827775883504551239252140090678390098842790303584621674249484971 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (54366813225219820767997041040842492464116235678198751130827775883504551239252140090678390098842790303584621674249484971 : Int) * 1099511627776 ≤ (75090122986 : Int) * 796069322168033781818541569571522755429660271544046039130782304465761567303511206141555413605958766234201391363694526464 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (75090122986) 1099511627776 := root129_rup_cert (75090122986 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 = (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS05.c1 = q11LiteralS005G032082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 = (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.c1) - q11LiteralS005G032082FS05.c0) = q11LiteralS005G032082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 = (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS05.s1 = q11LiteralS005G032082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 = (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS05.s1) - q11LiteralS005G032082FS05.s0) = q11LiteralS005G032082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-338587426228 : Int) * 274877906944 = (-84646856557 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS05.v.lo + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G032082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-338587426217 : Int) * 1099511627776 = (-338587426217 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS05.v.hi + (q11LiteralS005G032082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G032082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (75090122960 : Int) * 68719476736 = (4693132685 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G032082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (75090122986 : Int) * 549755813888 = (37545061493 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G032082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G032082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G032082FS07 : FS := ⟨((2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Rat) / 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089), ((-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359 : Rat) / 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641), ((1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Rat) / 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089), ((-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000 : Rat) / 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641), ⟨((-171820017603 : Rat) / 549755813888), ((-343640035193 : Rat) / 1099511627776)⟩, ⟨((52693417519 : Rat) / 1099511627776), ((26346708775 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G032082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 7 = q11LiteralS005G032082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G032082C q11LiteralS005G032082S 6 q11LiteralS005G032082FS06 q11LiteralS005G032082FS07
    q11LiteralS005G032082FS06_exact ?_
  have hBridge1 : q11LiteralS005G032082FS07.c0 = N3.frac (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G032082FS07.c1 = N3.frac (-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G032082FS07.s0 = N3.frac (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G032082FS07.s1 = N3.frac (-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G032082FS07.v.lo = N3.frac (-171820017603) (549755813888) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G032082FS07.v.hi = N3.frac (-343640035193) (1099511627776) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G032082FS07.d.lo = N3.frac (52693417519) (1099511627776) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G032082FS07.d.hi = N3.frac (26346708775) (549755813888) := by simp only [q11LiteralS005G032082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G032082C = N3.frac (-1113901530114459569) (1193901530114459569) := by simp only [q11LiteralS005G032082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G032082S = N3.frac (429679234800000000) (1193901530114459569) := by simp only [q11LiteralS005G032082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G032082FS06.c0 = N3.frac (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G032082FS06.c1 = N3.frac (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G032082FS06.s0 = N3.frac (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000) (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G032082FS06.s1 = N3.frac (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G032082FS06.v.lo = N3.frac (-84646856557) (274877906944) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G032082FS06.v.hi = N3.frac (-338587426217) (1099511627776) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G032082FS06.d.lo = N3.frac (4693132685) (68719476736) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G032082FS06.d.hi = N3.frac (37545061493) (549755813888) := by simp only [q11LiteralS005G032082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2227803060228919138 : Int) * (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) = (-6507853964545644433136991308385859160081493006254065411431211546807221801776978487389728860253748296377388231083789496375218353742015313706814718 : Int) * 1193901530114459569 * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.c1) = N3.frac (-6507853964545644433136991308385859160081493006254065411431211546807221801776978487389728860253748296377388231083789496375218353742015313706814718) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-6507853964545644433136991308385859160081493006254065411431211546807221801776978487389728860253748296377388231083789496375218353742015313706814718 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 - (-1725194821280526050238257289195997688414726475028971496288447570511131860483247212384790713363382619132893919 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) * (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) = (-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.c1) - q11LiteralS005G032082FS06.c0) = N3.frac (-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1113901530114459569 : Int) * (1193901530114459569 : Int) = (-2227803060228919138 : Int) * 1 * 1193901530114459569 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G032082C) = N3.frac (-2227803060228919138) (1193901530114459569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1193901530114459569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-2227803060228919138 : Int) * (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) = (-4121053073336088217330773471131913003113588117399205731077121331902451261390081572775772301062245892796353643944689244193112908943727360800000000 : Int) * 1193901530114459569 * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.s1) = N3.frac (-4121053073336088217330773471131913003113588117399205731077121331902451261390081572775772301062245892796353643944689244193112908943727360800000000) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4121053073336088217330773471131913003113588117399205731077121331902451261390081572775772301062245892796353643944689244193112908943727360800000000 : Int) * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 - (-2326155936845118845207728747767385629149383670239727661268445698553845821378170786710799924327068471200000000 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) * (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) = (-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 * 2896083323023172058378046384210475500111570987588660642834956177342106702066343882112252371756617380867106081 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.s1) - q11LiteralS005G032082FS06.s0) = N3.frac (-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000) (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) = (12948797866535110098812754951224494832570870703551714338777026968650488271555003704423911124276933495376556767350834121200000000 : Int) * 1 * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) = N3.frac (12948797866535110098812754951224494832570870703551714338777026968650488271555003704423911124276933495376556767350834121200000000) (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 ≤ (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G032082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * (-5980455295 : Int) * (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) = (-17470094370619323314530578439594901367089498292819673246622343464376937201653484232456502194466107761704524728425152298126293061475473745 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-17470094370619323314530578439594901367089498292819673246622343464376937201653484232456502194466107761704524728425152298126293061475473745) (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-84646856557 : Int) * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 + (-17470094370619323314530578439594901367089498292819673246622343464376937201653484232456502194466107761704524728425152298126293061475473745 : Int) * 274877906944) * (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) = (-1188182950816620785402629185738866241225755474480613218838174852069004743480294825205802570585034230971707373630239692716257013360717300037 : Int) * 274877906944 * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 := by decide +kernel
  have hBridge80 : (q11LiteralS005G032082FS06.v.lo + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-1188182950816620785402629185738866241225755474480613218838174852069004743480294825205802570585034230971707373630239692716257013360717300037) (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * (-2990227647 : Int) * (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Int) = (-8735047183849062630195785532910466066465114127828070074647448860347960723208961411652857708855881654664247045079208667848227399892006417 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-8735047183849062630195785532910466066465114127828070074647448860347960723208961411652857708855881654664247045079208667848227399892006417) (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-338587426217 : Int) * 1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 + (-8735047183849062630195785532910466066465114127828070074647448860347960723208961411652857708855881654664247045079208667848227399892006417 : Int) * 1099511627776) * (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Int) = (-1188182950775665565930830506621278963570915070175545634498898435313202585920202973777311784376944574965405538549917428127835395977631909147 : Int) * 1099511627776 * 1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 := by decide +kernel
  have hBridge90 : (q11LiteralS005G032082FS06.v.hi + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-1188182950775665565930830506621278963570915070175545634498898435313202585920202973777311784376944574965405538549917428127835395977631909147) (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 ≤ (12948797866535110098812754951224494832570870703551714338777026968650488271555003704423911124276933495376556767350834121200000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (12948797866535110098812754951224494832570870703551714338777026968650488271555003704423911124276933495376556767350834121200000000 : Int) * (-5980455295 : Int) * (3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336 : Int) = (-75624713637504494622903040587488278178856056798648657542643061288108995691363788855338470906046279266394127869307987346481652103515625 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-75624713637504494622903040587488278178856056798648657542643061288108995691363788855338470906046279266394127869307987346481652103515625) (3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((4693132685 : Int) * 3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336 + (-75624713637504494622903040587488278178856056798648657542643061288108995691363788855338470906046279266394127869307987346481652103515625 : Int) * 68719476736) * (237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504 : Int) = (11387173696036861586612494883044783032514489576477900368098413330642019404625793282265716393684613844398866241157729185817395678561023965 : Int) * 68719476736 * 3712610866459360159040305681736065493746200057956341222679825537319004082112647842323721834865506147480000608172586429346421436198158336 := by decide +kernel
  have hBridge104 : (q11LiteralS005G032082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (11387173696036861586612494883044783032514489576477900368098413330642019404625793282265716393684613844398866241157729185817395678561023965) (237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (12948797866535110098812754951224494832570870703551714338777026968650488271555003704423911124276933495376556767350834121200000000 : Int) * (-2990227647 : Int) * (1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168 : Int) = (-37812356812429592103182423565808223585900443031858083310602920127073527646145523201324018800472401779546217501364659314182801578515625 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 * 549755813888 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-37812356812429592103182423565808223585900443031858083310602920127073527646145523201324018800472401779546217501364659314182801578515625) (1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((37545061493 : Int) * 1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168 + (-37812356812429592103182423565808223585900443031858083310602920127073527646145523201324018800472401779546217501364659314182801578515625 : Int) * 549755813888) * (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Int) = (91097389619718589665219853447362188051078595435631607946139220465213290854343569507668686875085143608332620108470283246386685087099199877 : Int) * 549755813888 * 1856305433229680079520152840868032746873100028978170611339912768659502041056323921161860917432753073740000304086293214673210718099079168 := by decide +kernel
  have hBridge114 : (q11LiteralS005G032082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (91097389619718589665219853447362188051078595435631607946139220465213290854343569507668686875085143608332620108470283246386685087099199877) (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Nat) := by decide +kernel
  have hInt116 : (-343640035206 : Int) * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 ≤ (-1188182950816620785402629185738866241225755474480613218838174852069004743480294825205802570585034230971707373630239692716257013360717300037 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1188182950816620785402629185738866241225755474480613218838174852069004743480294825205802570585034230971707373630239692716257013360717300037 : Int) * 1099511627776 < ((-343640035206 : Int) + 1) * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G032082FS06.v.lo + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-343640035206) 1099511627776 := root129_rdn_cert (-343640035206 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 : Nat) := by decide +kernel
  have hInt120 : ((-343640035193 : Int) - 1) * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 < (-1188182950775665565930830506621278963570915070175545634498898435313202585920202973777311784376944574965405538549917428127835395977631909147 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1188182950775665565930830506621278963570915070175545634498898435313202585920202973777311784376944574965405538549917428127835395977631909147 : Int) * 1099511627776 ≤ (-343640035193 : Int) * 3801713527254384802857273018097731065596108859347293412024141350214660180083351390539491158902278295019520622768728503650735550666914136064 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G032082FS06.v.hi + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-343640035193) 1099511627776 := root129_rup_cert (-343640035193 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504 : Nat) := by decide +kernel
  have hInt124 : (52693417519 : Int) * 237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504 ≤ (11387173696036861586612494883044783032514489576477900368098413330642019404625793282265716393684613844398866241157729185817395678561023965 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (11387173696036861586612494883044783032514489576477900368098413330642019404625793282265716393684613844398866241157729185817395678561023965 : Int) * 1099511627776 < ((52693417519 : Int) + 1) * 237607095453399050178579563631108191599756803709205838251508834388416261255209461908718197431392393438720038923045531478170971916682133504 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G032082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (52693417519) 1099511627776 := root129_rdn_cert (52693417519 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 : Nat) := by decide +kernel
  have hInt128 : ((52693417550 : Int) - 1) * 1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 < (91097389619718589665219853447362188051078595435631607946139220465213290854343569507668686875085143608332620108470283246386685087099199877 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (91097389619718589665219853447362188051078595435631607946139220465213290854343569507668686875085143608332620108470283246386685087099199877 : Int) * 1099511627776 ≤ (52693417550 : Int) * 1900856763627192401428636509048865532798054429673646706012070675107330090041675695269745579451139147509760311384364251825367775333457068032 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G032082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (52693417550) 1099511627776 := root129_rup_cert (52693417550 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 = (2921198054139007373773969234159270037163533097327445743681015755235561409150786776754344452376030638266734962429838261691460911 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge134 : q11LiteralS005G032082FS06.c1 = q11LiteralS005G032082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 = (-4048759776397490592938726645038937046137261623223009599903305904219140242198221900527440359655805646414963865492475895093172956551007656853407359 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.c1) - q11LiteralS005G032082FS06.c0) = q11LiteralS005G032082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 = (1849828266647872871258964993032070690367267243364530619825289566950069753079286243489130160610990499339508109621547731600000000 : Int) * 3457638310696333794892118947334648569809459203813542819283740164077844547212727221030482868538709494732320875090161738308539089 := by decide +kernel
  have hBridge142 : q11LiteralS005G032082FS06.s1 = q11LiteralS005G032082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 = (-805348392066346447470630046873659330661799594975472053355184880954865510662721006334120998658565059886370545021084969125207376539272777600000000 : Int) * 4128079669722728073912597452208312685716482725972427719254952153473251431907771633983910582420870934981269181804352205046547179128992343146592641 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G032082C) * q11LiteralS005G032082FS06.s1) - q11LiteralS005G032082FS06.s0) = q11LiteralS005G032082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-343640035206 : Int) * 549755813888 = (-171820017603 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G032082FS06.v.lo + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G032082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-343640035193 : Int) * 1099511627776 = (-343640035193 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G032082FS06.v.hi + (q11LiteralS005G032082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G032082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (52693417519 : Int) * 1099511627776 = (52693417519 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G032082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G032082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (52693417550 : Int) * 549755813888 = (26346708775 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G032082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G032082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G032082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
