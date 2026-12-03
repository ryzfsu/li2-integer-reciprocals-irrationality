/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.Edges08_08
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import N3IntBridge

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeEndpointPi082PE : List EV := [q11EdgeEndpointPi082P00, q11EdgeEndpointPi082P01, q11EdgeEndpointPi082P02, q11EdgeEndpointPi082P03, q11EdgeEndpointPi082P04, q11EdgeEndpointPi082P05, q11EdgeEndpointPi082P06, q11EdgeEndpointPi082P07, q11EdgeEndpointPi082P08]
def q11EdgeEndpointPi082FE : List EV := [q11EdgeEndpointPi082F00, q11EdgeEndpointPi082F01, q11EdgeEndpointPi082F02, q11EdgeEndpointPi082F03, q11EdgeEndpointPi082F04]
theorem q11EdgeEndpointPi082PE_exact : q11PEdges q11EdgeEndpointPi082X q11EdgeEndpointPi082Y = q11EdgeEndpointPi082PE := by
  change [edge (q11EdgeEndpointPi082X - pinnedEdge 0) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 1) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 2) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 3) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 4) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 5) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 6) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 7) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X - pinnedEdge 8) q11EdgeEndpointPi082Y] = q11EdgeEndpointPi082PE
  rw [q11EdgeEndpointPi082P00_exact, q11EdgeEndpointPi082P01_exact, q11EdgeEndpointPi082P02_exact, q11EdgeEndpointPi082P03_exact, q11EdgeEndpointPi082P04_exact, q11EdgeEndpointPi082P05_exact, q11EdgeEndpointPi082P06_exact, q11EdgeEndpointPi082P07_exact, q11EdgeEndpointPi082P08_exact]
  rfl
theorem q11EdgeEndpointPi082FE_exact : q11FEdges q11EdgeEndpointPi082X q11EdgeEndpointPi082Y = q11EdgeEndpointPi082FE := by
  change [edge (q11EdgeEndpointPi082X + frequencyEdge 0) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X + frequencyEdge 1) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X + frequencyEdge 2) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X + frequencyEdge 3) q11EdgeEndpointPi082Y, edge (q11EdgeEndpointPi082X + frequencyEdge 4) q11EdgeEndpointPi082Y] = q11EdgeEndpointPi082FE
  rw [q11EdgeEndpointPi082F00_exact, q11EdgeEndpointPi082F01_exact, q11EdgeEndpointPi082F02_exact, q11EdgeEndpointPi082F03_exact, q11EdgeEndpointPi082F04_exact]
  rfl
def q11EdgeEndpointPi082W : QI := ⟨((-26468985112513557617183312007821 : Rat) / 62914560000000000000000000000000), ((-847007522161072721500611402108463 : Rat) / 2013265920000000000000000000000000)⟩
def q11EdgeEndpointPi082D : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpointPi082WCore_exact : q11WIcore q11EdgeEndpointPi082X q11EdgeEndpointPi082PE q11EdgeEndpointPi082FE q11EdgeEndpointPi082E0 q11EdgeEndpointPi082E2 q11LiteralEndpointPi082FS48 = q11EdgeEndpointPi082W := by
  exact q11WICore082_exact q11EdgeEndpointPi082X q11EdgeEndpointPi082PE q11EdgeEndpointPi082FE q11EdgeEndpointPi082E0 q11EdgeEndpointPi082E2 q11LiteralEndpointPi082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeEndpointPi082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div]
      have he2 : (QI.pt ((0 : Rat))).lo = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he3 : (QI.pt ((0 : Rat))).hi = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he4 : (1 / 2 : Rat) = N3.frac (1) 2 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he5 : (2 : Rat) = N3.frac (2) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he6 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he7 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he8 : (28 : Int) * 750000000000 = (7 : Int) * 3000000000000 := by decide +kernel
      have he9 : N3.frac 28 3000000000000 = N3.frac (7) 750000000000 := N3.eq he6 he7 he8
      have he10 : (28 : Rat) / 3000000000000 = N3.frac (7) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he9
      have he11 : (1 : Rat) / 8 = N3.frac (1) 8 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he12 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he13 : (1 : Int) ≠ 0 := by decide +kernel
      have he14 : (8 : Int) ≠ 0 := by decide +kernel
      have he15 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he16 : (7 : Int) * (8) * 93750000000 = (7 : Int) * 750000000000 * (1) := by decide +kernel
      have he17 : N3.frac (7) 750000000000 / N3.frac (1) 8 = N3.frac (7) 93750000000 := N3.div he12 he13 he14 he15 he16
      have he18 : (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (7) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he10 he11).trans he17
      have he19 : q11RhoPQ 0 = N3.frac (7) 93750000000 := by change (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he18
      have he20 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he21 : (1 : Int) ≠ 0 := by decide +kernel
      have he22 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he23 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he20 he21 he22
      have he24 : (0 : Rat) / 3000000000000 = N3.frac (0) 1 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he23
      have he25 : (1 : Int) ≠ 0 := by decide +kernel
      have he26 : (1 : Int) ≠ 0 := by decide +kernel
      have he27 : (8 : Int) ≠ 0 := by decide +kernel
      have he28 : (1 : Int) ≠ 0 := by decide +kernel
      have he29 : (0 : Int) * (8) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he30 : N3.frac (0) 1 / N3.frac (1) 8 = N3.frac (0) 1 := N3.div he25 he26 he27 he28 he29
      have he31 : (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he11).trans he30
      have he32 : q11RhoPQ 1 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he31
      have he33 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he34 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he35 : (107702656325 : Int) * 120000000000 = (4308106253 : Int) * 3000000000000 := by decide +kernel
      have he36 : N3.frac 107702656325 3000000000000 = N3.frac (4308106253) 120000000000 := N3.eq he33 he34 he35
      have he37 : (107702656325 : Rat) / 3000000000000 = N3.frac (4308106253) 120000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he36
      have he38 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he39 : (1 : Int) ≠ 0 := by decide +kernel
      have he40 : (8 : Int) ≠ 0 := by decide +kernel
      have he41 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he42 : (4308106253 : Int) * (8) * 15000000000 = (4308106253 : Int) * 120000000000 * (1) := by decide +kernel
      have he43 : N3.frac (4308106253) 120000000000 / N3.frac (1) 8 = N3.frac (4308106253) 15000000000 := N3.div he38 he39 he40 he41 he42
      have he44 : (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (4308106253) 15000000000 := (congrArg₂ (fun x y : Rat => x / y) he37 he11).trans he43
      have he45 : q11RhoPQ 2 = N3.frac (4308106253) 15000000000 := by change (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he44
      have he46 : (206939134529 : Rat) / 3000000000000 = N3.frac (206939134529) 3000000000000 := by simp only [zero_div, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he47 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he48 : (1 : Int) ≠ 0 := by decide +kernel
      have he49 : (8 : Int) ≠ 0 := by decide +kernel
      have he50 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he51 : (206939134529 : Int) * (8) * 375000000000 = (206939134529 : Int) * 3000000000000 * (1) := by decide +kernel
      have he52 : N3.frac (206939134529) 3000000000000 / N3.frac (1) 8 = N3.frac (206939134529) 375000000000 := N3.div he47 he48 he49 he50 he51
      have he53 : (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (206939134529) 375000000000 := (congrArg₂ (fun x y : Rat => x / y) he46 he11).trans he52
      have he54 : q11RhoPQ 3 = N3.frac (206939134529) 375000000000 := by change (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he53
      have he55 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he56 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he57 : (260854191850 : Int) * 60000000000 = (5217083837 : Int) * 3000000000000 := by decide +kernel
      have he58 : N3.frac 260854191850 3000000000000 = N3.frac (5217083837) 60000000000 := N3.eq he55 he56 he57
      have he59 : (260854191850 : Rat) / 3000000000000 = N3.frac (5217083837) 60000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he58
      have he60 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he61 : (1 : Int) ≠ 0 := by decide +kernel
      have he62 : (8 : Int) ≠ 0 := by decide +kernel
      have he63 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he64 : (5217083837 : Int) * (8) * 7500000000 = (5217083837 : Int) * 60000000000 * (1) := by decide +kernel
      have he65 : N3.frac (5217083837) 60000000000 / N3.frac (1) 8 = N3.frac (5217083837) 7500000000 := N3.div he60 he61 he62 he63 he64
      have he66 : (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (5217083837) 7500000000 := (congrArg₂ (fun x y : Rat => x / y) he59 he11).trans he65
      have he67 : q11RhoPQ 4 = N3.frac (5217083837) 7500000000 := by change (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he66
      have he68 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he69 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he70 : (321658806124 : Int) * 750000000000 = (80414701531 : Int) * 3000000000000 := by decide +kernel
      have he71 : N3.frac 321658806124 3000000000000 = N3.frac (80414701531) 750000000000 := N3.eq he68 he69 he70
      have he72 : (321658806124 : Rat) / 3000000000000 = N3.frac (80414701531) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he71
      have he73 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he74 : (1 : Int) ≠ 0 := by decide +kernel
      have he75 : (8 : Int) ≠ 0 := by decide +kernel
      have he76 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he77 : (80414701531 : Int) * (8) * 93750000000 = (80414701531 : Int) * 750000000000 * (1) := by decide +kernel
      have he78 : N3.frac (80414701531) 750000000000 / N3.frac (1) 8 = N3.frac (80414701531) 93750000000 := N3.div he73 he74 he75 he76 he77
      have he79 : (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (80414701531) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he72 he11).trans he78
      have he80 : q11RhoPQ 5 = N3.frac (80414701531) 93750000000 := by change (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he79
      have he81 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he82 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he83 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he84 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he81 he82 he83
      have he85 : (374999999996 : Rat) / 3000000000000 = N3.frac (93749999999) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he84
      have he86 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he87 : (1 : Int) ≠ 0 := by decide +kernel
      have he88 : (8 : Int) ≠ 0 := by decide +kernel
      have he89 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he90 : (93749999999 : Int) * (8) * 93750000000 = (93749999999 : Int) * 750000000000 * (1) := by decide +kernel
      have he91 : N3.frac (93749999999) 750000000000 / N3.frac (1) 8 = N3.frac (93749999999) 93750000000 := N3.div he86 he87 he88 he89 he90
      have he92 : (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (93749999999) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he85 he11).trans he91
      have he93 : q11RhoPQ 6 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he94 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he95 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he96 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he97 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he94 he95 he96
      have he98 : q11RhoPQ 7 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he99 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he100 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he101 : (2334546252656 : Int) * 187500000000 = (145909140791 : Int) * 3000000000000 := by decide +kernel
      have he102 : N3.frac 2334546252656 3000000000000 = N3.frac (145909140791) 187500000000 := N3.eq he99 he100 he101
      have he103 : (2334546252656 : Rat) / 3000000000000 = N3.frac (145909140791) 187500000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he102
      have he104 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he105 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he106 : (1 : Int) ≠ 0 := by decide +kernel
      have he107 : (1 : Int) ≠ 0 := by decide +kernel
      have he108 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he109 : (145909140791 : Int) * (1) * 187500000000 = (145909140791 : Int) * 187500000000 * (1) := by decide +kernel
      have he110 : N3.frac (145909140791) 187500000000 / N3.frac (1) 1 = N3.frac (145909140791) 187500000000 := N3.div he105 he106 he107 he108 he109
      have he111 : (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (145909140791) 187500000000 := (congrArg₂ (fun x y : Rat => x / y) he103 he104).trans he110
      have he112 : q11RhoFQ 0 = N3.frac (145909140791) 187500000000 := by change (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he111
      have he113 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he114 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he115 : (652078675810 : Int) * 300000000000 = (65207867581 : Int) * 3000000000000 := by decide +kernel
      have he116 : N3.frac 652078675810 3000000000000 = N3.frac (65207867581) 300000000000 := N3.eq he113 he114 he115
      have he117 : (652078675810 : Rat) / 3000000000000 = N3.frac (65207867581) 300000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he116
      have he118 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he119 : (1 : Int) ≠ 0 := by decide +kernel
      have he120 : (1 : Int) ≠ 0 := by decide +kernel
      have he121 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he122 : (65207867581 : Int) * (1) * 300000000000 = (65207867581 : Int) * 300000000000 * (1) := by decide +kernel
      have he123 : N3.frac (65207867581) 300000000000 / N3.frac (1) 1 = N3.frac (65207867581) 300000000000 := N3.div he118 he119 he120 he121 he122
      have he124 : (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (65207867581) 300000000000 := (congrArg₂ (fun x y : Rat => x / y) he117 he104).trans he123
      have he125 : q11RhoFQ 1 = N3.frac (65207867581) 300000000000 := by change (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he124
      have he126 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he127 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he128 : (13375071534 : Int) * 500000000000 = (2229178589 : Int) * 3000000000000 := by decide +kernel
      have he129 : N3.frac 13375071534 3000000000000 = N3.frac (2229178589) 500000000000 := N3.eq he126 he127 he128
      have he130 : (13375071534 : Rat) / 3000000000000 = N3.frac (2229178589) 500000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he129
      have he131 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he132 : (1 : Int) ≠ 0 := by decide +kernel
      have he133 : (1 : Int) ≠ 0 := by decide +kernel
      have he134 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he135 : (2229178589 : Int) * (1) * 500000000000 = (2229178589 : Int) * 500000000000 * (1) := by decide +kernel
      have he136 : N3.frac (2229178589) 500000000000 / N3.frac (1) 1 = N3.frac (2229178589) 500000000000 := N3.div he131 he132 he133 he134 he135
      have he137 : (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (2229178589) 500000000000 := (congrArg₂ (fun x y : Rat => x / y) he130 he104).trans he136
      have he138 : q11RhoFQ 2 = N3.frac (2229178589) 500000000000 := by change (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he137
      have he139 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he140 : (1 : Int) ≠ 0 := by decide +kernel
      have he141 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he142 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he139 he140 he141
      have he143 : (1 : Int) ≠ 0 := by decide +kernel
      have he144 : (1 : Int) ≠ 0 := by decide +kernel
      have he145 : (1 : Int) ≠ 0 := by decide +kernel
      have he146 : (1 : Int) ≠ 0 := by decide +kernel
      have he147 : (0 : Int) * (1) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he148 : N3.frac (0) 1 / N3.frac (1) 1 = N3.frac (0) 1 := N3.div he143 he144 he145 he146 he147
      have he149 : (((0 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he104).trans he148
      have he150 : q11RhoFQ 3 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he149
      have he151 : (q11EdgeGlobals082L11).lo = N3.frac (1257187716482548928405104471) 524288000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he152 : (q11EdgeGlobals082L11).hi = N3.frac (157148464642155793327314923) 65536000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he153 : (q11EdgeGlobals082L2).lo = N3.frac (693147180559945309417) 1000000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he154 : (q11EdgeGlobals082L2).hi = N3.frac (346573590279972654709) 500000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he155 : (q11EdgeGlobals082MLC).lo = N3.frac (4462013570425458314171) 51539607552000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he156 : (q11EdgeGlobals082MLC).hi = N3.frac (8924027140935469454039) 103079215104000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he157 : q11EdgeEndpointPi082X = N3.frac (-751) 5000 := by simp only [q11EdgeEndpointPi082X, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he158 : q11EdgeEndpointPi082Xp = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082Xp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he159 : q11EdgeEndpointPi082Yp = N3.frac (-229) 200 := by simp only [q11EdgeEndpointPi082Yp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he160 : (q11LiteralEndpointPi082FS48.v).lo = N3.frac (-88045298729) 274877906944 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he161 : (q11LiteralEndpointPi082FS48.v).hi = N3.frac (-22011324679) 68719476736 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he162 : (q11EdgeEndpointPi082P00.g).lo = N3.frac (842995016253) 1099511627776 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he163 : (q11EdgeEndpointPi082P00.g).hi = N3.frac (13171797129) 17179869184 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he164 : (q11EdgeEndpointPi082P01.g).lo = N3.frac (474668112543) 549755813888 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he165 : (q11EdgeEndpointPi082P01.g).hi = N3.frac (14833378517) 17179869184 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he166 : (q11EdgeEndpointPi082P02.g).lo = N3.frac (511325145415) 549755813888 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he167 : (q11EdgeEndpointPi082P02.g).hi = N3.frac (63915643177) 68719476736 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he168 : (q11EdgeEndpointPi082P03.g).lo = N3.frac (534688351791) 549755813888 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he169 : (q11EdgeEndpointPi082P03.g).hi = N3.frac (33418021987) 34359738368 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he170 : (q11EdgeEndpointPi082P04.g).lo = N3.frac (1093844210455) 1099511627776 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he171 : (q11EdgeEndpointPi082P04.g).hi = N3.frac (1093844210457) 1099511627776 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he172 : (q11EdgeEndpointPi082P05.g).lo = N3.frac (68697837939) 68719476736 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he173 : (q11EdgeEndpointPi082P05.g).hi = N3.frac (549582703513) 549755813888 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he174 : (q11EdgeEndpointPi082P06.g).lo = N3.frac (1087687255959) 1099511627776 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he175 : (q11EdgeEndpointPi082P06.g).hi = N3.frac (271921813995) 274877906944 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he176 : (q11EdgeEndpointPi082P07.g).lo = N3.frac (132655393081) 137438953472 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he177 : (q11EdgeEndpointPi082P07.g).hi = N3.frac (530621572325) 549755813888 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he178 : (q11EdgeEndpointPi082P08.g).lo = N3.frac (1021305080927) 1099511627776 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he179 : (q11EdgeEndpointPi082P08.g).hi = N3.frac (1021305080929) 1099511627776 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he180 : (q11EdgeEndpointPi082F00.g).lo = N3.frac (-394300110049) 549755813888 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he181 : (q11EdgeEndpointPi082F00.g).hi = N3.frac (-788600220097) 1099511627776 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he182 : (q11EdgeEndpointPi082F01.g).lo = N3.frac (-1038949214827) 1099511627776 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he183 : (q11EdgeEndpointPi082F01.g).hi = N3.frac (-129868651853) 137438953472 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he184 : (q11EdgeEndpointPi082F02.g).lo = N3.frac (-23522323255) 68719476736 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he185 : (q11EdgeEndpointPi082F02.g).hi = N3.frac (-376357170667) 1099511627776 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he186 : (q11EdgeEndpointPi082F03.g).lo = N3.frac (384705579157) 549755813888 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he187 : (q11EdgeEndpointPi082F03.g).hi = N3.frac (96176394933) 137438953472 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he188 : (q11EdgeEndpointPi082F04.g).lo = N3.frac (2248469278193) 1099511627776 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he189 : (q11EdgeEndpointPi082F04.g).hi = N3.frac (562117319549) 274877906944 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he190 : (q11EdgeEndpointPi082E0.g).lo = N3.frac (478229601117) 1099511627776 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he191 : (q11EdgeEndpointPi082E0.g).hi = N3.frac (478229601135) 1099511627776 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he192 : (q11EdgeEndpointPi082E2.g).lo = N3.frac (69281744515) 137438953472 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he193 : (q11EdgeEndpointPi082E2.g).hi = N3.frac (138563489031) 274877906944 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he194 : (0 : Int) < 5000 := by decide +kernel
      have he195 : (0 : Int) < 1 := by decide +kernel
      have he196 : (-751 : Int) * 1 < (0 : Int) * 5000 := by decide +kernel
      have he197 : q11EdgeEndpointPi082X < (0 : Rat) := by rw [he157] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he194 he195 he196)
      have he198 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082X := not_le_of_gt he197
      have he199 : (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)).lo = (q11EdgeEndpointPi082X) * ((q11EdgeGlobals082L11).hi) := by simp only [QI.smul, if_neg he198]
      have he200 : (5000 : Int) ≠ 0 := by decide +kernel
      have he201 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he202 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he203 : (-751 : Int) * (157148464642155793327314923) * 327680000000000000000000000000 = (-118018496946259000788813507173 : Int) * 5000 * (65536000000000000000000000) := by decide +kernel
      have he204 : N3.frac (-751) 5000 * N3.frac (157148464642155793327314923) 65536000000000000000000000 = N3.frac (-118018496946259000788813507173) 327680000000000000000000000000 := N3.mul he200 he201 he202 he203
      have he205 : (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)).lo = N3.frac (-118018496946259000788813507173) 327680000000000000000000000000 := he199.trans ((congrArg₂ (fun x y : Rat => x * y) he157 he152).trans he204)
      have he206 : (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)).hi = (q11EdgeEndpointPi082X) * ((q11EdgeGlobals082L11).lo) := by simp only [QI.smul, if_neg he198]
      have he207 : (5000 : Int) ≠ 0 := by decide +kernel
      have he208 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he209 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he210 : (-751 : Int) * (1257187716482548928405104471) * 2621440000000000000000000000000 = (-944147975078394245232233457721 : Int) * 5000 * (524288000000000000000000000) := by decide +kernel
      have he211 : N3.frac (-751) 5000 * N3.frac (1257187716482548928405104471) 524288000000000000000000000 = N3.frac (-944147975078394245232233457721) 2621440000000000000000000000000 := N3.mul he207 he208 he209 he210
      have he212 : (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)).hi = N3.frac (-944147975078394245232233457721) 2621440000000000000000000000000 := he206.trans ((congrArg₂ (fun x y : Rat => x * y) he157 he151).trans he211)
      have he213 : (QI.pt ((1 / 2 : Rat))).lo = N3.frac (1) 2 := by simpa only [QI.pt] using he4
      have he214 : (QI.pt ((1 / 2 : Rat))).hi = N3.frac (1) 2 := by simpa only [QI.pt] using he4
      have he215 : (0 : Int) < 2 := by decide +kernel
      have he216 : (0 : Int) < 1 := by decide +kernel
      have he217 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
      have he218 : (0 : Rat) ≤ (1 / 2 : Rat) := by rw [he4] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he216 he215 he217)
      have he219 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).lo = ((1 / 2 : Rat)) * ((q11EdgeGlobals082L2).lo) := by simp only [QI.smul, if_pos he218]
      have he220 : (2 : Int) ≠ 0 := by decide +kernel
      have he221 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he222 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he223 : (1 : Int) * (693147180559945309417) * 2000000000000000000000 = (693147180559945309417 : Int) * 2 * (1000000000000000000000) := by decide +kernel
      have he224 : N3.frac (1) 2 * N3.frac (693147180559945309417) 1000000000000000000000 = N3.frac (693147180559945309417) 2000000000000000000000 := N3.mul he220 he221 he222 he223
      have he225 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).lo = N3.frac (693147180559945309417) 2000000000000000000000 := he219.trans ((congrArg₂ (fun x y : Rat => x * y) he4 he153).trans he224)
      have he226 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).hi = ((1 / 2 : Rat)) * ((q11EdgeGlobals082L2).hi) := by simp only [QI.smul, if_pos he218]
      have he227 : (2 : Int) ≠ 0 := by decide +kernel
      have he228 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he229 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he230 : (1 : Int) * (346573590279972654709) * 1000000000000000000000 = (346573590279972654709 : Int) * 2 * (500000000000000000000) := by decide +kernel
      have he231 : N3.frac (1) 2 * N3.frac (346573590279972654709) 500000000000000000000 = N3.frac (346573590279972654709) 1000000000000000000000 := N3.mul he227 he228 he229 he230
      have he232 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).hi = N3.frac (346573590279972654709) 1000000000000000000000 := he226.trans ((congrArg₂ (fun x y : Rat => x * y) he4 he154).trans he231)
      have he233 : (2 : Int) ≠ 0 := by decide +kernel
      have he234 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he235 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he236 : ((1 : Int) * 2000000000000000000000 + (693147180559945309417 : Int) * 2) * 2000000000000000000000 = (1693147180559945309417 : Int) * 2 * 2000000000000000000000 := by decide +kernel
      have he237 : N3.frac (1) 2 + N3.frac (693147180559945309417) 2000000000000000000000 = N3.frac (1693147180559945309417) 2000000000000000000000 := N3.add he233 he234 he235 he236
      have he238 : (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))).lo = N3.frac (1693147180559945309417) 2000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he213 he225).trans he237
      have he239 : (2 : Int) ≠ 0 := by decide +kernel
      have he240 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he241 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he242 : ((1 : Int) * 1000000000000000000000 + (346573590279972654709 : Int) * 2) * 1000000000000000000000 = (846573590279972654709 : Int) * 2 * 1000000000000000000000 := by decide +kernel
      have he243 : N3.frac (1) 2 + N3.frac (346573590279972654709) 1000000000000000000000 = N3.frac (846573590279972654709) 1000000000000000000000 := N3.add he239 he240 he241 he242
      have he244 : (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))).hi = N3.frac (846573590279972654709) 1000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he214 he232).trans he243
      have he245 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he246 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have he247 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he248 : ((842995016253 : Int) * 17179869184 - (14833378517 : Int) * 1099511627776) * 1099511627776 = (-106341208835 : Int) * 1099511627776 * 17179869184 := by decide +kernel
      have he249 : N3.frac (842995016253) 1099511627776 - N3.frac (14833378517) 17179869184 = N3.frac (-106341208835) 1099511627776 := N3.sub he245 he246 he247 he248
      have he250 : (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)).lo = N3.frac (-106341208835) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he162 he165).trans he249
      have he251 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have he252 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he253 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he254 : ((13171797129 : Int) * 549755813888 - (474668112543 : Int) * 17179869184) * 549755813888 = (-53170604415 : Int) * 17179869184 * 549755813888 := by decide +kernel
      have he255 : N3.frac (13171797129) 17179869184 - N3.frac (474668112543) 549755813888 = N3.frac (-53170604415) 549755813888 := N3.sub he251 he252 he253 he254
      have he256 : (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)).hi = N3.frac (-53170604415) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he163 he164).trans he255
      have he257 : (0 : Int) < 93750000000 := by decide +kernel
      have he258 : (0 : Int) < 1 := by decide +kernel
      have he259 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
      have he260 : (0 : Rat) ≤ q11RhoPQ 0 := by rw [he19] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he258 he257 he259)
      have he261 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g))).lo = (q11RhoPQ 0) * ((QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)).lo) := by simp only [QI.smul, if_pos he260]
      have he262 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he263 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he264 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he265 : (7 : Int) * (-106341208835) * 20615843020800000000000 = (-148877692369 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he266 : N3.frac (7) 93750000000 * N3.frac (-106341208835) 1099511627776 = N3.frac (-148877692369) 20615843020800000000000 := N3.mul he262 he263 he264 he265
      have he267 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g))).lo = N3.frac (-148877692369) 20615843020800000000000 := he261.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he250).trans he266)
      have he268 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g))).hi = (q11RhoPQ 0) * ((QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)).hi) := by simp only [QI.smul, if_pos he260]
      have he269 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he270 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he271 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he272 : (7 : Int) * (-53170604415) * 3435973836800000000000 = (-24812948727 : Int) * 93750000000 * (549755813888) := by decide +kernel
      have he273 : N3.frac (7) 93750000000 * N3.frac (-53170604415) 549755813888 = N3.frac (-24812948727) 3435973836800000000000 := N3.mul he269 he270 he271 he272
      have he274 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g))).hi = N3.frac (-24812948727) 3435973836800000000000 := he268.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he256).trans he273)
      have he275 : (1 : Int) ≠ 0 := by decide +kernel
      have he276 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he277 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he278 : ((0 : Int) * 20615843020800000000000 + (-148877692369 : Int) * 1) * 20615843020800000000000 = (-148877692369 : Int) * 1 * 20615843020800000000000 := by decide +kernel
      have he279 : N3.frac (0) 1 + N3.frac (-148877692369) 20615843020800000000000 = N3.frac (-148877692369) 20615843020800000000000 := N3.add he275 he276 he277 he278
      have he280 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))).lo = N3.frac (-148877692369) 20615843020800000000000 := (congrArg₂ (fun x y : Rat => x + y) he2 he267).trans he279
      have he281 : (1 : Int) ≠ 0 := by decide +kernel
      have he282 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he283 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he284 : ((0 : Int) * 3435973836800000000000 + (-24812948727 : Int) * 1) * 3435973836800000000000 = (-24812948727 : Int) * 1 * 3435973836800000000000 := by decide +kernel
      have he285 : N3.frac (0) 1 + N3.frac (-24812948727) 3435973836800000000000 = N3.frac (-24812948727) 3435973836800000000000 := N3.add he281 he282 he283 he284
      have he286 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))).hi = N3.frac (-24812948727) 3435973836800000000000 := (congrArg₂ (fun x y : Rat => x + y) he3 he274).trans he285
      have he287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he288 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he289 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he290 : ((474668112543 : Int) * 68719476736 - (63915643177 : Int) * 549755813888) * 549755813888 = (-36657032873 : Int) * 549755813888 * 68719476736 := by decide +kernel
      have he291 : N3.frac (474668112543) 549755813888 - N3.frac (63915643177) 68719476736 = N3.frac (-36657032873) 549755813888 := N3.sub he287 he288 he289 he290
      have he292 : (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)).lo = N3.frac (-36657032873) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he164 he167).trans he291
      have he293 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have he294 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he295 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he296 : ((14833378517 : Int) * 549755813888 - (511325145415 : Int) * 17179869184) * 549755813888 = (-36657032871 : Int) * 17179869184 * 549755813888 := by decide +kernel
      have he297 : N3.frac (14833378517) 17179869184 - N3.frac (511325145415) 549755813888 = N3.frac (-36657032871) 549755813888 := N3.sub he293 he294 he295 he296
      have he298 : (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)).hi = N3.frac (-36657032871) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he165 he166).trans he297
      have he299 : (0 : Int) < 1 := by decide +kernel
      have he300 : (0 : Int) < 1 := by decide +kernel
      have he301 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he302 : (0 : Rat) ≤ q11RhoPQ 1 := by rw [he32] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he300 he299 he301)
      have he303 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g))).lo = (q11RhoPQ 1) * ((QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)).lo) := by simp only [QI.smul, if_pos he302]
      have he304 : (1 : Int) ≠ 0 := by decide +kernel
      have he305 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he306 : (1 : Int) ≠ 0 := by decide +kernel
      have he307 : (0 : Int) * (-36657032873) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he308 : N3.frac (0) 1 * N3.frac (-36657032873) 549755813888 = N3.frac (0) 1 := N3.mul he304 he305 he306 he307
      have he309 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g))).lo = N3.frac (0) 1 := he303.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he292).trans he308)
      have he310 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g))).hi = (q11RhoPQ 1) * ((QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)).hi) := by simp only [QI.smul, if_pos he302]
      have he311 : (1 : Int) ≠ 0 := by decide +kernel
      have he312 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he313 : (1 : Int) ≠ 0 := by decide +kernel
      have he314 : (0 : Int) * (-36657032871) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he315 : N3.frac (0) 1 * N3.frac (-36657032871) 549755813888 = N3.frac (0) 1 := N3.mul he311 he312 he313 he314
      have he316 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g))).hi = N3.frac (0) 1 := he310.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he298).trans he315)
      have he317 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he318 : (1 : Int) ≠ 0 := by decide +kernel
      have he319 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he320 : ((-148877692369 : Int) * 1 + (0 : Int) * 20615843020800000000000) * 20615843020800000000000 = (-148877692369 : Int) * 20615843020800000000000 * 1 := by decide +kernel
      have he321 : N3.frac (-148877692369) 20615843020800000000000 + N3.frac (0) 1 = N3.frac (-148877692369) 20615843020800000000000 := N3.add he317 he318 he319 he320
      have he322 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))).lo = N3.frac (-148877692369) 20615843020800000000000 := (congrArg₂ (fun x y : Rat => x + y) he280 he309).trans he321
      have he323 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he324 : (1 : Int) ≠ 0 := by decide +kernel
      have he325 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he326 : ((-24812948727 : Int) * 1 + (0 : Int) * 3435973836800000000000) * 3435973836800000000000 = (-24812948727 : Int) * 3435973836800000000000 * 1 := by decide +kernel
      have he327 : N3.frac (-24812948727) 3435973836800000000000 + N3.frac (0) 1 = N3.frac (-24812948727) 3435973836800000000000 := N3.add he323 he324 he325 he326
      have he328 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))).hi = N3.frac (-24812948727) 3435973836800000000000 := (congrArg₂ (fun x y : Rat => x + y) he286 he316).trans he327
      have he329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he330 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have he331 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he332 : ((511325145415 : Int) * 34359738368 - (33418021987 : Int) * 549755813888) * 549755813888 = (-23363206377 : Int) * 549755813888 * 34359738368 := by decide +kernel
      have he333 : N3.frac (511325145415) 549755813888 - N3.frac (33418021987) 34359738368 = N3.frac (-23363206377) 549755813888 := N3.sub he329 he330 he331 he332
      have he334 : (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)).lo = N3.frac (-23363206377) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he166 he169).trans he333
      have he335 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he336 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he337 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he338 : ((63915643177 : Int) * 549755813888 - (534688351791 : Int) * 68719476736) * 549755813888 = (-23363206375 : Int) * 68719476736 * 549755813888 := by decide +kernel
      have he339 : N3.frac (63915643177) 68719476736 - N3.frac (534688351791) 549755813888 = N3.frac (-23363206375) 549755813888 := N3.sub he335 he336 he337 he338
      have he340 : (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)).hi = N3.frac (-23363206375) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he167 he168).trans he339
      have he341 : (0 : Int) < 15000000000 := by decide +kernel
      have he342 : (0 : Int) < 1 := by decide +kernel
      have he343 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
      have he344 : (0 : Rat) ≤ q11RhoPQ 2 := by rw [he45] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he342 he341 he343)
      have he345 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g))).lo = (q11RhoPQ 2) * ((QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)).lo) := by simp only [QI.smul, if_pos he344]
      have he346 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he347 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he348 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have he349 : (4308106253 : Int) * (-23363206377) * 2748779069440000000000 = (-33550391827627725127 : Int) * 15000000000 * (549755813888) := by decide +kernel
      have he350 : N3.frac (4308106253) 15000000000 * N3.frac (-23363206377) 549755813888 = N3.frac (-33550391827627725127) 2748779069440000000000 := N3.mul he346 he347 he348 he349
      have he351 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g))).lo = N3.frac (-33550391827627725127) 2748779069440000000000 := he345.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he334).trans he350)
      have he352 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g))).hi = (q11RhoPQ 2) * ((QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)).hi) := by simp only [QI.smul, if_pos he344]
      have he353 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he354 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he355 : (65970697666560000000 : Int) ≠ 0 := by decide +kernel
      have he356 : (4308106253 : Int) * (-23363206375) * 65970697666560000000 = (-805209403794135703 : Int) * 15000000000 * (549755813888) := by decide +kernel
      have he357 : N3.frac (4308106253) 15000000000 * N3.frac (-23363206375) 549755813888 = N3.frac (-805209403794135703) 65970697666560000000 := N3.mul he353 he354 he355 he356
      have he358 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g))).hi = N3.frac (-805209403794135703) 65970697666560000000 := he352.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he340).trans he357)
      have he359 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he360 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have he361 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he362 : ((-148877692369 : Int) * 2748779069440000000000 + (-33550391827627725127 : Int) * 20615843020800000000000) * 41231686041600000000000 = (-503255877712171261643 : Int) * 20615843020800000000000 * 2748779069440000000000 := by decide +kernel
      have he363 : N3.frac (-148877692369) 20615843020800000000000 + N3.frac (-33550391827627725127) 2748779069440000000000 = N3.frac (-503255877712171261643) 41231686041600000000000 := N3.add he359 he360 he361 he362
      have he364 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))).lo = N3.frac (-503255877712171261643) 41231686041600000000000 := (congrArg₂ (fun x y : Rat => x + y) he322 he351).trans he363
      have he365 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have he366 : (65970697666560000000 : Int) ≠ 0 := by decide +kernel
      have he367 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he368 : ((-24812948727 : Int) * 65970697666560000000 + (-805209403794135703 : Int) * 3435973836800000000000) * 41231686041600000000000 = (-503255877669090199099 : Int) * 3435973836800000000000 * 65970697666560000000 := by decide +kernel
      have he369 : N3.frac (-24812948727) 3435973836800000000000 + N3.frac (-805209403794135703) 65970697666560000000 = N3.frac (-503255877669090199099) 41231686041600000000000 := N3.add he365 he366 he367 he368
      have he370 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))).hi = N3.frac (-503255877669090199099) 41231686041600000000000 := (congrArg₂ (fun x y : Rat => x + y) he328 he358).trans he369
      have he371 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he372 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he373 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he374 : ((534688351791 : Int) * 1099511627776 - (1093844210457 : Int) * 549755813888) * 1099511627776 = (-24467506875 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he375 : N3.frac (534688351791) 549755813888 - N3.frac (1093844210457) 1099511627776 = N3.frac (-24467506875) 1099511627776 := N3.sub he371 he372 he373 he374
      have he376 : (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)).lo = N3.frac (-24467506875) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he168 he171).trans he375
      have he377 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have he378 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he380 : ((33418021987 : Int) * 1099511627776 - (1093844210455 : Int) * 34359738368) * 1099511627776 = (-24467506871 : Int) * 34359738368 * 1099511627776 := by decide +kernel
      have he381 : N3.frac (33418021987) 34359738368 - N3.frac (1093844210455) 1099511627776 = N3.frac (-24467506871) 1099511627776 := N3.sub he377 he378 he379 he380
      have he382 : (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)).hi = N3.frac (-24467506871) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he169 he170).trans he381
      have he383 : (0 : Int) < 375000000000 := by decide +kernel
      have he384 : (0 : Int) < 1 := by decide +kernel
      have he385 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
      have he386 : (0 : Rat) ≤ q11RhoPQ 3 := by rw [he54] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he384 he383 he385)
      have he387 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g))).lo = (q11RhoPQ 3) * ((QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)).lo) := by simp only [QI.smul, if_pos he386]
      have he388 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he389 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he390 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have he391 : (206939134529 : Int) * (-24467506875) * 219902325555200000000 = (-2700418504957257273 : Int) * 375000000000 * (1099511627776) := by decide +kernel
      have he392 : N3.frac (206939134529) 375000000000 * N3.frac (-24467506875) 1099511627776 = N3.frac (-2700418504957257273) 219902325555200000000 := N3.mul he388 he389 he390 he391
      have he393 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g))).lo = N3.frac (-2700418504957257273) 219902325555200000000 := he387.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he376).trans he392)
      have he394 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g))).hi = (q11RhoPQ 3) * ((QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)).hi) := by simp only [QI.smul, if_pos he386]
      have he395 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he396 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he397 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he398 : (206939134529 : Int) * (-24467506871) * 412316860416000000000000 = (-5063284695967100848759 : Int) * 375000000000 * (1099511627776) := by decide +kernel
      have he399 : N3.frac (206939134529) 375000000000 * N3.frac (-24467506871) 1099511627776 = N3.frac (-5063284695967100848759) 412316860416000000000000 := N3.mul he395 he396 he397 he398
      have he400 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g))).hi = N3.frac (-5063284695967100848759) 412316860416000000000000 := he394.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he382).trans he399)
      have he401 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he402 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have he403 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have he404 : ((-503255877712171261643 : Int) * 219902325555200000000 + (-2700418504957257273 : Int) * 41231686041600000000000) * 82463372083200000000000 = (-2019168694783314000661 : Int) * 41231686041600000000000 * 219902325555200000000 := by decide +kernel
      have he405 : N3.frac (-503255877712171261643) 41231686041600000000000 + N3.frac (-2700418504957257273) 219902325555200000000 = N3.frac (-2019168694783314000661) 82463372083200000000000 := N3.add he401 he402 he403 he404
      have he406 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))).lo = N3.frac (-2019168694783314000661) 82463372083200000000000 := (congrArg₂ (fun x y : Rat => x + y) he364 he393).trans he405
      have he407 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he408 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he409 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he410 : ((-503255877669090199099 : Int) * 412316860416000000000000 + (-5063284695967100848759 : Int) * 41231686041600000000000) * 412316860416000000000000 = (-10095843472658002839749 : Int) * 41231686041600000000000 * 412316860416000000000000 := by decide +kernel
      have he411 : N3.frac (-503255877669090199099) 41231686041600000000000 + N3.frac (-5063284695967100848759) 412316860416000000000000 = N3.frac (-10095843472658002839749) 412316860416000000000000 := N3.add he407 he408 he409 he410
      have he412 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))).hi = N3.frac (-10095843472658002839749) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he370 he400).trans he411
      have he413 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he414 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he415 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he416 : ((1093844210455 : Int) * 549755813888 - (549582703513 : Int) * 1099511627776) * 1099511627776 = (-5321196571 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have he417 : N3.frac (1093844210455) 1099511627776 - N3.frac (549582703513) 549755813888 = N3.frac (-5321196571) 1099511627776 := N3.sub he413 he414 he415 he416
      have he418 : (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)).lo = N3.frac (-5321196571) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he170 he173).trans he417
      have he419 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he420 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he421 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he422 : ((1093844210457 : Int) * 68719476736 - (68697837939 : Int) * 1099511627776) * 1099511627776 = (-5321196567 : Int) * 1099511627776 * 68719476736 := by decide +kernel
      have he423 : N3.frac (1093844210457) 1099511627776 - N3.frac (68697837939) 68719476736 = N3.frac (-5321196567) 1099511627776 := N3.sub he419 he420 he421 he422
      have he424 : (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)).hi = N3.frac (-5321196567) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he171 he172).trans he423
      have he425 : (0 : Int) < 7500000000 := by decide +kernel
      have he426 : (0 : Int) < 1 := by decide +kernel
      have he427 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
      have he428 : (0 : Rat) ≤ q11RhoPQ 4 := by rw [he67] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he426 he425 he427)
      have he429 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g))).lo = (q11RhoPQ 4) * ((QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)).lo) := by simp only [QI.smul, if_pos he428]
      have he430 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he432 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have he433 : (5217083837 : Int) * (-5321196571) * 8246337208320000000000 = (-27761128624063922927 : Int) * 7500000000 * (1099511627776) := by decide +kernel
      have he434 : N3.frac (5217083837) 7500000000 * N3.frac (-5321196571) 1099511627776 = N3.frac (-27761128624063922927) 8246337208320000000000 := N3.mul he430 he431 he432 he433
      have he435 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g))).lo = N3.frac (-27761128624063922927) 8246337208320000000000 := he429.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he418).trans he434)
      have he436 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g))).hi = (q11RhoPQ 4) * ((QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)).hi) := by simp only [QI.smul, if_pos he428]
      have he437 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he439 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have he440 : (5217083837 : Int) * (-5321196567) * 2748779069440000000000 = (-9253709534398529193 : Int) * 7500000000 * (1099511627776) := by decide +kernel
      have he441 : N3.frac (5217083837) 7500000000 * N3.frac (-5321196567) 1099511627776 = N3.frac (-9253709534398529193) 2748779069440000000000 := N3.mul he437 he438 he439 he440
      have he442 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g))).hi = N3.frac (-9253709534398529193) 2748779069440000000000 := he436.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he424).trans he441)
      have he443 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have he444 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have he445 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have he446 : ((-2019168694783314000661 : Int) * 8246337208320000000000 + (-27761128624063922927 : Int) * 82463372083200000000000) * 27487790694400000000000 = (-765593327007984409977 : Int) * 82463372083200000000000 * 8246337208320000000000 := by decide +kernel
      have he447 : N3.frac (-2019168694783314000661) 82463372083200000000000 + N3.frac (-27761128624063922927) 8246337208320000000000 = N3.frac (-765593327007984409977) 27487790694400000000000 := N3.add he443 he444 he445 he446
      have he448 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))).lo = N3.frac (-765593327007984409977) 27487790694400000000000 := (congrArg₂ (fun x y : Rat => x + y) he406 he435).trans he447
      have he449 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he450 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have he451 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he452 : ((-10095843472658002839749 : Int) * 2748779069440000000000 + (-9253709534398529193 : Int) * 412316860416000000000000) * 412316860416000000000000 = (-11483899902817782218699 : Int) * 412316860416000000000000 * 2748779069440000000000 := by decide +kernel
      have he453 : N3.frac (-10095843472658002839749) 412316860416000000000000 + N3.frac (-9253709534398529193) 2748779069440000000000 = N3.frac (-11483899902817782218699) 412316860416000000000000 := N3.add he449 he450 he451 he452
      have he454 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))).hi = N3.frac (-11483899902817782218699) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he412 he442).trans he453
      have he455 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he456 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he457 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he458 : ((68697837939 : Int) * 274877906944 - (271921813995 : Int) * 68719476736) * 274877906944 = (2869537761 : Int) * 68719476736 * 274877906944 := by decide +kernel
      have he459 : N3.frac (68697837939) 68719476736 - N3.frac (271921813995) 274877906944 = N3.frac (2869537761) 274877906944 := N3.sub he455 he456 he457 he458
      have he460 : (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)).lo = N3.frac (2869537761) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he172 he175).trans he459
      have he461 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he462 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he463 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he464 : ((549582703513 : Int) * 1099511627776 - (1087687255959 : Int) * 549755813888) * 1099511627776 = (11478151067 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he465 : N3.frac (549582703513) 549755813888 - N3.frac (1087687255959) 1099511627776 = N3.frac (11478151067) 1099511627776 := N3.sub he461 he462 he463 he464
      have he466 : (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)).hi = N3.frac (11478151067) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he173 he174).trans he465
      have he467 : (0 : Int) < 93750000000 := by decide +kernel
      have he468 : (0 : Int) < 1 := by decide +kernel
      have he469 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
      have he470 : (0 : Rat) ≤ q11RhoPQ 5 := by rw [he80] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he468 he467 he469)
      have he471 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g))).lo = (q11RhoPQ 5) * ((QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)).lo) := by simp only [QI.smul, if_pos he470]
      have he472 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he473 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he474 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he475 : (80414701531 : Int) * (2869537761) * 8589934592000000000000 = (76917674194249670697 : Int) * 93750000000 * (274877906944) := by decide +kernel
      have he476 : N3.frac (80414701531) 93750000000 * N3.frac (2869537761) 274877906944 = N3.frac (76917674194249670697) 8589934592000000000000 := N3.mul he472 he473 he474 he475
      have he477 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g))).lo = N3.frac (76917674194249670697) 8589934592000000000000 := he471.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he460).trans he476)
      have he478 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g))).hi = (q11RhoPQ 5) * ((QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)).hi) := by simp only [QI.smul, if_pos he470]
      have he479 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he481 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he482 : (80414701531 : Int) * (11478151067) * 103079215104000000000000 = (923012092180534183577 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he483 : N3.frac (80414701531) 93750000000 * N3.frac (11478151067) 1099511627776 = N3.frac (923012092180534183577) 103079215104000000000000 := N3.mul he479 he480 he481 he482
      have he484 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g))).hi = N3.frac (923012092180534183577) 103079215104000000000000 := he478.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he466).trans he483)
      have he485 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have he486 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he487 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he488 : ((-765593327007984409977 : Int) * 8589934592000000000000 + (76917674194249670697 : Int) * 27487790694400000000000) * 137438953472000000000000 = (-2597283847931927318733 : Int) * 27487790694400000000000 * 8589934592000000000000 := by decide +kernel
      have he489 : N3.frac (-765593327007984409977) 27487790694400000000000 + N3.frac (76917674194249670697) 8589934592000000000000 = N3.frac (-2597283847931927318733) 137438953472000000000000 := N3.add he485 he486 he487 he488
      have he490 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))).lo = N3.frac (-2597283847931927318733) 137438953472000000000000 := (congrArg₂ (fun x y : Rat => x + y) he448 he477).trans he489
      have he491 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he492 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he493 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he494 : ((-11483899902817782218699 : Int) * 103079215104000000000000 + (923012092180534183577 : Int) * 412316860416000000000000) * 137438953472000000000000 = (-2597283844698548494797 : Int) * 412316860416000000000000 * 103079215104000000000000 := by decide +kernel
      have he495 : N3.frac (-11483899902817782218699) 412316860416000000000000 + N3.frac (923012092180534183577) 103079215104000000000000 = N3.frac (-2597283844698548494797) 137438953472000000000000 := N3.add he491 he492 he493 he494
      have he496 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))).hi = N3.frac (-2597283844698548494797) 137438953472000000000000 := (congrArg₂ (fun x y : Rat => x + y) he454 he484).trans he495
      have he497 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he498 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he499 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he500 : ((1087687255959 : Int) * 549755813888 - (530621572325 : Int) * 1099511627776) * 1099511627776 = (26444111309 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have he501 : N3.frac (1087687255959) 1099511627776 - N3.frac (530621572325) 549755813888 = N3.frac (26444111309) 1099511627776 := N3.sub he497 he498 he499 he500
      have he502 : (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)).lo = N3.frac (26444111309) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he174 he177).trans he501
      have he503 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he504 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he505 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he506 : ((271921813995 : Int) * 137438953472 - (132655393081 : Int) * 274877906944) * 274877906944 = (6611027833 : Int) * 274877906944 * 137438953472 := by decide +kernel
      have he507 : N3.frac (271921813995) 274877906944 - N3.frac (132655393081) 137438953472 = N3.frac (6611027833) 274877906944 := N3.sub he503 he504 he505 he506
      have he508 : (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)).hi = N3.frac (6611027833) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he175 he176).trans he507
      have he509 : (0 : Int) < 93750000000 := by decide +kernel
      have he510 : (0 : Int) < 1 := by decide +kernel
      have he511 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he512 : (0 : Rat) ≤ q11RhoPQ 6 := by rw [he93] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he510 he509 he511)
      have he513 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g))).lo = (q11RhoPQ 6) * ((QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)).lo) := by simp only [QI.smul, if_pos he512]
      have he514 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he515 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he516 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he517 : (93749999999 : Int) * (26444111309) * 103079215104000000000000 = (2479135435192305888691 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he518 : N3.frac (93749999999) 93750000000 * N3.frac (26444111309) 1099511627776 = N3.frac (2479135435192305888691) 103079215104000000000000 := N3.mul he514 he515 he516 he517
      have he519 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g))).lo = N3.frac (2479135435192305888691) 103079215104000000000000 := he513.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he502).trans he518)
      have he520 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g))).hi = (q11RhoPQ 6) * ((QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)).hi) := by simp only [QI.smul, if_pos he512]
      have he521 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he522 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he523 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he524 : (93749999999 : Int) * (6611027833) * 25769803776000000000000 = (619783859337138972167 : Int) * 93750000000 * (274877906944) := by decide +kernel
      have he525 : N3.frac (93749999999) 93750000000 * N3.frac (6611027833) 274877906944 = N3.frac (619783859337138972167) 25769803776000000000000 := N3.mul he521 he522 he523 he524
      have he526 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g))).hi = N3.frac (619783859337138972167) 25769803776000000000000 := he520.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he508).trans he525)
      have he527 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he528 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he529 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have he530 : ((-2597283847931927318733 : Int) * 103079215104000000000000 + (2479135435192305888691 : Int) * 137438953472000000000000) * 82463372083200000000000 = (424938039394688319713 : Int) * 137438953472000000000000 * 103079215104000000000000 := by decide +kernel
      have he531 : N3.frac (-2597283847931927318733) 137438953472000000000000 + N3.frac (2479135435192305888691) 103079215104000000000000 = N3.frac (424938039394688319713) 82463372083200000000000 := N3.add he527 he528 he529 he530
      have he532 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))).lo = N3.frac (424938039394688319713) 82463372083200000000000 := (congrArg₂ (fun x y : Rat => x + y) he490 he519).trans he531
      have he533 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he534 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he535 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he536 : ((-2597283844698548494797 : Int) * 25769803776000000000000 + (619783859337138972167 : Int) * 137438953472000000000000) * 412316860416000000000000 = (2124690215298578070281 : Int) * 137438953472000000000000 * 25769803776000000000000 := by decide +kernel
      have he537 : N3.frac (-2597283844698548494797) 137438953472000000000000 + N3.frac (619783859337138972167) 25769803776000000000000 = N3.frac (2124690215298578070281) 412316860416000000000000 := N3.add he533 he534 he535 he536
      have he538 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))).hi = N3.frac (2124690215298578070281) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he496 he526).trans he537
      have he539 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he540 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he541 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he542 : ((132655393081 : Int) * 1099511627776 - (1021305080929 : Int) * 137438953472) * 1099511627776 = (39938063719 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have he543 : N3.frac (132655393081) 137438953472 - N3.frac (1021305080929) 1099511627776 = N3.frac (39938063719) 1099511627776 := N3.sub he539 he540 he541 he542
      have he544 : (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)).lo = N3.frac (39938063719) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he176 he179).trans he543
      have he545 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he546 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he548 : ((530621572325 : Int) * 1099511627776 - (1021305080927 : Int) * 549755813888) * 1099511627776 = (39938063723 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he549 : N3.frac (530621572325) 549755813888 - N3.frac (1021305080927) 1099511627776 = N3.frac (39938063723) 1099511627776 := N3.sub he545 he546 he547 he548
      have he550 : (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)).hi = N3.frac (39938063723) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he177 he178).trans he549
      have he551 : (0 : Int) < 93750000000 := by decide +kernel
      have he552 : (0 : Int) < 1 := by decide +kernel
      have he553 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he554 : (0 : Rat) ≤ q11RhoPQ 7 := by rw [he98] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he552 he551 he553)
      have he555 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))).lo = (q11RhoPQ 7) * ((QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)).lo) := by simp only [QI.smul, if_pos he554]
      have he556 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he557 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he558 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he559 : (93749999999 : Int) * (39938063719) * 103079215104000000000000 = (3744193473616311936281 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he560 : N3.frac (93749999999) 93750000000 * N3.frac (39938063719) 1099511627776 = N3.frac (3744193473616311936281) 103079215104000000000000 := N3.mul he556 he557 he558 he559
      have he561 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))).lo = N3.frac (3744193473616311936281) 103079215104000000000000 := he555.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he544).trans he560)
      have he562 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))).hi = (q11RhoPQ 7) * ((QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)).hi) := by simp only [QI.smul, if_pos he554]
      have he563 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he564 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he565 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he566 : (93749999999 : Int) * (39938063723) * 103079215104000000000000 = (3744193473991311936277 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he567 : N3.frac (93749999999) 93750000000 * N3.frac (39938063723) 1099511627776 = N3.frac (3744193473991311936277) 103079215104000000000000 := N3.mul he563 he564 he565 he566
      have he568 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))).hi = N3.frac (3744193473991311936277) 103079215104000000000000 := he562.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he550).trans he567)
      have he569 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have he570 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he571 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he572 : ((424938039394688319713 : Int) * 103079215104000000000000 + (3744193473616311936281 : Int) * 82463372083200000000000) * 137438953472000000000000 = (5700488030479563114563 : Int) * 82463372083200000000000 * 103079215104000000000000 := by decide +kernel
      have he573 : N3.frac (424938039394688319713) 82463372083200000000000 + N3.frac (3744193473616311936281) 103079215104000000000000 = N3.frac (5700488030479563114563) 137438953472000000000000 := N3.add he569 he570 he571 he572
      have he574 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))).lo = N3.frac (5700488030479563114563) 137438953472000000000000 := (congrArg₂ (fun x y : Rat => x + y) he532 he561).trans he573
      have he575 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he576 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he577 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he578 : ((2124690215298578070281 : Int) * 103079215104000000000000 + (3744193473991311936277 : Int) * 412316860416000000000000) * 137438953472000000000000 = (5700488037087941938463 : Int) * 412316860416000000000000 * 103079215104000000000000 := by decide +kernel
      have he579 : N3.frac (2124690215298578070281) 412316860416000000000000 + N3.frac (3744193473991311936277) 103079215104000000000000 = N3.frac (5700488037087941938463) 137438953472000000000000 := N3.add he575 he576 he577 he578
      have he580 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))).hi = N3.frac (5700488037087941938463) 137438953472000000000000 := (congrArg₂ (fun x y : Rat => x + y) he538 he568).trans he579
      have he581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he583 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he584 : ((-1038949214827 : Int) * 1099511627776 - (-788600220097 : Int) * 1099511627776) * 549755813888 = (-125174497365 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he585 : N3.frac (-1038949214827) 1099511627776 - N3.frac (-788600220097) 1099511627776 = N3.frac (-125174497365) 549755813888 := N3.sub he581 he582 he583 he584
      have he586 : (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)).lo = N3.frac (-125174497365) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he182 he181).trans he585
      have he587 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he588 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he589 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he590 : ((-129868651853 : Int) * 549755813888 - (-394300110049 : Int) * 137438953472) * 549755813888 = (-125174497363 : Int) * 137438953472 * 549755813888 := by decide +kernel
      have he591 : N3.frac (-129868651853) 137438953472 - N3.frac (-394300110049) 549755813888 = N3.frac (-125174497363) 549755813888 := N3.sub he587 he588 he589 he590
      have he592 : (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)).hi = N3.frac (-125174497363) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he183 he180).trans he591
      have he593 : (0 : Int) < 187500000000 := by decide +kernel
      have he594 : (0 : Int) < 1 := by decide +kernel
      have he595 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
      have he596 : (0 : Rat) ≤ q11RhoFQ 0 := by rw [he112] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he594 he593 he595)
      have he597 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g))).lo = (q11RhoFQ 0) * ((QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)).lo) := by simp only [QI.smul, if_pos he596]
      have he598 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he599 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he600 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have he601 : (145909140791 : Int) * (-125174497365) * 6871947673600000000000 = (-1217606890631496234381 : Int) * 187500000000 * (549755813888) := by decide +kernel
      have he602 : N3.frac (145909140791) 187500000000 * N3.frac (-125174497365) 549755813888 = N3.frac (-1217606890631496234381) 6871947673600000000000 := N3.mul he598 he599 he600 he601
      have he603 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g))).lo = N3.frac (-1217606890631496234381) 6871947673600000000000 := he597.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he586).trans he602)
      have he604 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g))).hi = (q11RhoFQ 0) * ((QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)).hi) := by simp only [QI.smul, if_pos he596]
      have he605 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he606 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he607 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he608 : (145909140791 : Int) * (-125174497363) * 103079215104000000000000 = (-18264103359180625234133 : Int) * 187500000000 * (549755813888) := by decide +kernel
      have he609 : N3.frac (145909140791) 187500000000 * N3.frac (-125174497363) 549755813888 = N3.frac (-18264103359180625234133) 103079215104000000000000 := N3.mul he605 he606 he607 he608
      have he610 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g))).hi = N3.frac (-18264103359180625234133) 103079215104000000000000 := he604.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he592).trans he609)
      have he611 : (1 : Int) ≠ 0 := by decide +kernel
      have he612 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have he613 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have he614 : ((0 : Int) * 6871947673600000000000 + (-1217606890631496234381 : Int) * 1) * 6871947673600000000000 = (-1217606890631496234381 : Int) * 1 * 6871947673600000000000 := by decide +kernel
      have he615 : N3.frac (0) 1 + N3.frac (-1217606890631496234381) 6871947673600000000000 = N3.frac (-1217606890631496234381) 6871947673600000000000 := N3.add he611 he612 he613 he614
      have he616 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))).lo = N3.frac (-1217606890631496234381) 6871947673600000000000 := (congrArg₂ (fun x y : Rat => x + y) he2 he603).trans he615
      have he617 : (1 : Int) ≠ 0 := by decide +kernel
      have he618 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he619 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he620 : ((0 : Int) * 103079215104000000000000 + (-18264103359180625234133 : Int) * 1) * 103079215104000000000000 = (-18264103359180625234133 : Int) * 1 * 103079215104000000000000 := by decide +kernel
      have he621 : N3.frac (0) 1 + N3.frac (-18264103359180625234133) 103079215104000000000000 = N3.frac (-18264103359180625234133) 103079215104000000000000 := N3.add he617 he618 he619 he620
      have he622 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))).hi = N3.frac (-18264103359180625234133) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x + y) he3 he610).trans he621
      have he623 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he624 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he625 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he626 : ((-23522323255 : Int) * 137438953472 - (-129868651853 : Int) * 68719476736) * 137438953472 = (82824005343 : Int) * 68719476736 * 137438953472 := by decide +kernel
      have he627 : N3.frac (-23522323255) 68719476736 - N3.frac (-129868651853) 137438953472 = N3.frac (82824005343) 137438953472 := N3.sub he623 he624 he625 he626
      have he628 : (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)).lo = N3.frac (82824005343) 137438953472 := (congrArg₂ (fun x y : Rat => x - y) he184 he183).trans he627
      have he629 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he631 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have he632 : ((-376357170667 : Int) * 1099511627776 - (-1038949214827 : Int) * 1099511627776) * 8589934592 = (5176500345 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he633 : N3.frac (-376357170667) 1099511627776 - N3.frac (-1038949214827) 1099511627776 = N3.frac (5176500345) 8589934592 := N3.sub he629 he630 he631 he632
      have he634 : (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)).hi = N3.frac (5176500345) 8589934592 := (congrArg₂ (fun x y : Rat => x - y) he185 he182).trans he633
      have he635 : (0 : Int) < 300000000000 := by decide +kernel
      have he636 : (0 : Int) < 1 := by decide +kernel
      have he637 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
      have he638 : (0 : Rat) ≤ q11RhoFQ 1 := by rw [he125] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he636 he635 he637)
      have he639 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g))).lo = (q11RhoFQ 1) * ((QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)).lo) := by simp only [QI.smul, if_pos he638]
      have he640 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he641 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he642 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he643 : (65207867581 : Int) * (82824005343) * 13743895347200000000000 = (1800258924311460161761 : Int) * 300000000000 * (137438953472) := by decide +kernel
      have he644 : N3.frac (65207867581) 300000000000 * N3.frac (82824005343) 137438953472 = N3.frac (1800258924311460161761) 13743895347200000000000 := N3.mul he640 he641 he642 he643
      have he645 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g))).lo = N3.frac (1800258924311460161761) 13743895347200000000000 := he639.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he628).trans he644)
      have he646 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g))).hi = (q11RhoFQ 1) * ((QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)).hi) := by simp only [QI.smul, if_pos he638]
      have he647 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he648 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have he649 : (171798691840000000000 : Int) ≠ 0 := by decide +kernel
      have he650 : (65207867581 : Int) * (5176500345) * 171798691840000000000 = (22503236601984054363 : Int) * 300000000000 * (8589934592) := by decide +kernel
      have he651 : N3.frac (65207867581) 300000000000 * N3.frac (5176500345) 8589934592 = N3.frac (22503236601984054363) 171798691840000000000 := N3.mul he647 he648 he649 he650
      have he652 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g))).hi = N3.frac (22503236601984054363) 171798691840000000000 := he646.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he634).trans he651)
      have he653 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have he654 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he655 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he656 : ((-1217606890631496234381 : Int) * 13743895347200000000000 + (1800258924311460161761 : Int) * 6871947673600000000000) * 13743895347200000000000 = (-634954856951532307001 : Int) * 6871947673600000000000 * 13743895347200000000000 := by decide +kernel
      have he657 : N3.frac (-1217606890631496234381) 6871947673600000000000 + N3.frac (1800258924311460161761) 13743895347200000000000 = N3.frac (-634954856951532307001) 13743895347200000000000 := N3.add he653 he654 he655 he656
      have he658 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))).lo = N3.frac (-634954856951532307001) 13743895347200000000000 := (congrArg₂ (fun x y : Rat => x + y) he616 he645).trans he657
      have he659 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he660 : (171798691840000000000 : Int) ≠ 0 := by decide +kernel
      have he661 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he662 : ((-18264103359180625234133 : Int) * 171798691840000000000 + (22503236601984054363 : Int) * 103079215104000000000000) * 103079215104000000000000 = (-4762161397990192616333 : Int) * 103079215104000000000000 * 171798691840000000000 := by decide +kernel
      have he663 : N3.frac (-18264103359180625234133) 103079215104000000000000 + N3.frac (22503236601984054363) 171798691840000000000 = N3.frac (-4762161397990192616333) 103079215104000000000000 := N3.add he659 he660 he661 he662
      have he664 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))).hi = N3.frac (-4762161397990192616333) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x + y) he622 he652).trans he663
      have he665 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he666 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he668 : ((384705579157 : Int) * 1099511627776 - (-376357170667 : Int) * 549755813888) * 1099511627776 = (1145768328981 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he669 : N3.frac (384705579157) 549755813888 - N3.frac (-376357170667) 1099511627776 = N3.frac (1145768328981) 1099511627776 := N3.sub he665 he666 he667 he668
      have he670 : (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)).lo = N3.frac (1145768328981) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he186 he185).trans he669
      have he671 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he672 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he673 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he674 : ((96176394933 : Int) * 68719476736 - (-23522323255 : Int) * 137438953472) * 137438953472 = (143221041443 : Int) * 137438953472 * 68719476736 := by decide +kernel
      have he675 : N3.frac (96176394933) 137438953472 - N3.frac (-23522323255) 68719476736 = N3.frac (143221041443) 137438953472 := N3.sub he671 he672 he673 he674
      have he676 : (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)).hi = N3.frac (143221041443) 137438953472 := (congrArg₂ (fun x y : Rat => x - y) he187 he184).trans he675
      have he677 : (0 : Int) < 500000000000 := by decide +kernel
      have he678 : (0 : Int) < 1 := by decide +kernel
      have he679 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
      have he680 : (0 : Rat) ≤ q11RhoFQ 2 := by rw [he138] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he678 he677 he679)
      have he681 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g))).lo = (q11RhoFQ 2) * ((QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)).lo) := by simp only [QI.smul, if_pos he680]
      have he682 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he684 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he685 : (2229178589 : Int) * (1145768328981) * 549755813888000000000000 = (2554122226918753387809 : Int) * 500000000000 * (1099511627776) := by decide +kernel
      have he686 : N3.frac (2229178589) 500000000000 * N3.frac (1145768328981) 1099511627776 = N3.frac (2554122226918753387809) 549755813888000000000000 := N3.mul he682 he683 he684 he685
      have he687 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g))).lo = N3.frac (2554122226918753387809) 549755813888000000000000 := he681.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he670).trans he686)
      have he688 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g))).hi = (q11RhoFQ 2) * ((QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)).hi) := by simp only [QI.smul, if_pos he680]
      have he689 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he690 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he691 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he692 : (2229178589 : Int) * (143221041443) * 68719476736000000000000 = (319265279079017263927 : Int) * 500000000000 * (137438953472) := by decide +kernel
      have he693 : N3.frac (2229178589) 500000000000 * N3.frac (143221041443) 137438953472 = N3.frac (319265279079017263927) 68719476736000000000000 := N3.mul he689 he690 he691 he692
      have he694 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g))).hi = N3.frac (319265279079017263927) 68719476736000000000000 := he688.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he676).trans he693)
      have he695 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he696 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he697 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he698 : ((-634954856951532307001 : Int) * 549755813888000000000000 + (2554122226918753387809 : Int) * 13743895347200000000000) * 549755813888000000000000 = (-22844072051142538892231 : Int) * 13743895347200000000000 * 549755813888000000000000 := by decide +kernel
      have he699 : N3.frac (-634954856951532307001) 13743895347200000000000 + N3.frac (2554122226918753387809) 549755813888000000000000 = N3.frac (-22844072051142538892231) 549755813888000000000000 := N3.add he695 he696 he697 he698
      have he700 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))).lo = N3.frac (-22844072051142538892231) 549755813888000000000000 := (congrArg₂ (fun x y : Rat => x + y) he658 he687).trans he699
      have he701 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he702 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he703 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he704 : ((-4762161397990192616333 : Int) * 68719476736000000000000 + (319265279079017263927 : Int) * 103079215104000000000000) * 41231686041600000000000 = (-1713305391748666688177 : Int) * 103079215104000000000000 * 68719476736000000000000 := by decide +kernel
      have he705 : N3.frac (-4762161397990192616333) 103079215104000000000000 + N3.frac (319265279079017263927) 68719476736000000000000 = N3.frac (-1713305391748666688177) 41231686041600000000000 := N3.add he701 he702 he703 he704
      have he706 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))).hi = N3.frac (-1713305391748666688177) 41231686041600000000000 := (congrArg₂ (fun x y : Rat => x + y) he664 he694).trans he705
      have he707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he708 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he710 : ((2248469278193 : Int) * 137438953472 - (96176394933 : Int) * 1099511627776) * 1099511627776 = (1479058118729 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have he711 : N3.frac (2248469278193) 1099511627776 - N3.frac (96176394933) 137438953472 = N3.frac (1479058118729) 1099511627776 := N3.sub he707 he708 he709 he710
      have he712 : (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)).lo = N3.frac (1479058118729) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he188 he187).trans he711
      have he713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he714 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he715 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he716 : ((562117319549 : Int) * 549755813888 - (384705579157 : Int) * 274877906944) * 549755813888 = (739529059941 : Int) * 274877906944 * 549755813888 := by decide +kernel
      have he717 : N3.frac (562117319549) 274877906944 - N3.frac (384705579157) 549755813888 = N3.frac (739529059941) 549755813888 := N3.sub he713 he714 he715 he716
      have he718 : (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)).hi = N3.frac (739529059941) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he189 he186).trans he717
      have he719 : (0 : Int) < 1 := by decide +kernel
      have he720 : (0 : Int) < 1 := by decide +kernel
      have he721 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he722 : (0 : Rat) ≤ q11RhoFQ 3 := by rw [he150] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he720 he719 he721)
      have he723 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))).lo = (q11RhoFQ 3) * ((QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)).lo) := by simp only [QI.smul, if_pos he722]
      have he724 : (1 : Int) ≠ 0 := by decide +kernel
      have he725 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he726 : (1 : Int) ≠ 0 := by decide +kernel
      have he727 : (0 : Int) * (1479058118729) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he728 : N3.frac (0) 1 * N3.frac (1479058118729) 1099511627776 = N3.frac (0) 1 := N3.mul he724 he725 he726 he727
      have he729 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))).lo = N3.frac (0) 1 := he723.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he712).trans he728)
      have he730 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))).hi = (q11RhoFQ 3) * ((QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)).hi) := by simp only [QI.smul, if_pos he722]
      have he731 : (1 : Int) ≠ 0 := by decide +kernel
      have he732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he733 : (1 : Int) ≠ 0 := by decide +kernel
      have he734 : (0 : Int) * (739529059941) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he735 : N3.frac (0) 1 * N3.frac (739529059941) 549755813888 = N3.frac (0) 1 := N3.mul he731 he732 he733 he734
      have he736 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))).hi = N3.frac (0) 1 := he730.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he718).trans he735)
      have he737 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he738 : (1 : Int) ≠ 0 := by decide +kernel
      have he739 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he740 : ((-22844072051142538892231 : Int) * 1 + (0 : Int) * 549755813888000000000000) * 549755813888000000000000 = (-22844072051142538892231 : Int) * 549755813888000000000000 * 1 := by decide +kernel
      have he741 : N3.frac (-22844072051142538892231) 549755813888000000000000 + N3.frac (0) 1 = N3.frac (-22844072051142538892231) 549755813888000000000000 := N3.add he737 he738 he739 he740
      have he742 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)))).lo = N3.frac (-22844072051142538892231) 549755813888000000000000 := (congrArg₂ (fun x y : Rat => x + y) he700 he729).trans he741
      have he743 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he744 : (1 : Int) ≠ 0 := by decide +kernel
      have he745 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he746 : ((-1713305391748666688177 : Int) * 1 + (0 : Int) * 41231686041600000000000) * 41231686041600000000000 = (-1713305391748666688177 : Int) * 41231686041600000000000 * 1 := by decide +kernel
      have he747 : N3.frac (-1713305391748666688177) 41231686041600000000000 + N3.frac (0) 1 = N3.frac (-1713305391748666688177) 41231686041600000000000 := N3.add he743 he744 he745 he746
      have he748 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g)))).hi = N3.frac (-1713305391748666688177) 41231686041600000000000 := (congrArg₂ (fun x y : Rat => x + y) he706 he736).trans he747
      have he749 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he751 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he752 : ((842995016253 : Int) * 1099511627776 - (1021305080929 : Int) * 1099511627776) * 274877906944 = (-44577516169 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he753 : N3.frac (842995016253) 1099511627776 - N3.frac (1021305080929) 1099511627776 = N3.frac (-44577516169) 274877906944 := N3.sub he749 he750 he751 he752
      have he754 : (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)).lo = N3.frac (-44577516169) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he162 he179).trans he753
      have he755 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have he756 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he757 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he758 : ((13171797129 : Int) * 1099511627776 - (1021305080927 : Int) * 17179869184) * 1099511627776 = (-178310064671 : Int) * 17179869184 * 1099511627776 := by decide +kernel
      have he759 : N3.frac (13171797129) 17179869184 - N3.frac (1021305080927) 1099511627776 = N3.frac (-178310064671) 1099511627776 := N3.sub he755 he756 he757 he758
      have he760 : (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)).hi = N3.frac (-178310064671) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he163 he178).trans he759
      have he761 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he762 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he763 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he764 : ((478229601117 : Int) * 274877906944 - (138563489031 : Int) * 1099511627776) * 1099511627776 = (-76024355007 : Int) * 1099511627776 * 274877906944 := by decide +kernel
      have he765 : N3.frac (478229601117) 1099511627776 - N3.frac (138563489031) 274877906944 = N3.frac (-76024355007) 1099511627776 := N3.sub he761 he762 he763 he764
      have he766 : (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g)).lo = N3.frac (-76024355007) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he190 he193).trans he765
      have he767 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he768 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he769 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he770 : ((478229601135 : Int) * 137438953472 - (69281744515 : Int) * 1099511627776) * 1099511627776 = (-76024354985 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have he771 : N3.frac (478229601135) 1099511627776 - N3.frac (69281744515) 137438953472 = N3.frac (-76024354985) 1099511627776 := N3.sub he767 he768 he769 he770
      have he772 : (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g)).hi = N3.frac (-76024354985) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he191 he192).trans he771
      have he773 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he774 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he775 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he776 : ((-44577516169 : Int) * 1099511627776 + (-76024355007 : Int) * 274877906944) * 1099511627776 = (-254334419683 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have he777 : N3.frac (-44577516169) 274877906944 + N3.frac (-76024355007) 1099511627776 = N3.frac (-254334419683) 1099511627776 := N3.add he773 he774 he775 he776
      have he778 : (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))).lo = N3.frac (-254334419683) 1099511627776 := (congrArg₂ (fun x y : Rat => x + y) he754 he766).trans he777
      have he779 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he780 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he781 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he782 : ((-178310064671 : Int) * 1099511627776 + (-76024354985 : Int) * 1099511627776) * 137438953472 = (-31791802457 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he783 : N3.frac (-178310064671) 1099511627776 + N3.frac (-76024354985) 1099511627776 = N3.frac (-31791802457) 137438953472 := N3.add he779 he780 he781 he782
      have he784 : (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))).hi = N3.frac (-31791802457) 137438953472 := (congrArg₂ (fun x y : Rat => x + y) he760 he772).trans he783
      have he785 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he786 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he787 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he788 : ((-394300110049 : Int) * 1099511627776 - (478229601135 : Int) * 549755813888) * 1099511627776 = (-1266829821233 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he789 : N3.frac (-394300110049) 549755813888 - N3.frac (478229601135) 1099511627776 = N3.frac (-1266829821233) 1099511627776 := N3.sub he785 he786 he787 he788
      have he790 : (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g)).lo = N3.frac (-1266829821233) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he180 he191).trans he789
      have he791 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he792 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he793 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he794 : ((-788600220097 : Int) * 1099511627776 - (478229601117 : Int) * 1099511627776) * 549755813888 = (-633414910607 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he795 : N3.frac (-788600220097) 1099511627776 - N3.frac (478229601117) 1099511627776 = N3.frac (-633414910607) 549755813888 := N3.sub he791 he792 he793 he794
      have he796 : (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g)).hi = N3.frac (-633414910607) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he181 he190).trans he795
      have he797 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he798 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he799 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he800 : ((-118018496946259000788813507173 : Int) * 1099511627776 + (-1266829821233 : Int) * 327680000000000000000000000000) * 163840000000000000000000000000 = (-247781602186790932660642105149 : Int) * 327680000000000000000000000000 * 1099511627776 := by decide +kernel
      have he801 : N3.frac (-118018496946259000788813507173) 327680000000000000000000000000 + N3.frac (-1266829821233) 1099511627776 = N3.frac (-247781602186790932660642105149) 163840000000000000000000000000 := N3.add he797 he798 he799 he800
      have he802 : (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))).lo = N3.frac (-247781602186790932660642105149) 163840000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he205 he790).trans he801
      have he803 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he804 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he805 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he806 : ((-944147975078394245232233457721 : Int) * 549755813888 + (-633414910607 : Int) * 2621440000000000000000000000000) * 2621440000000000000000000000000 = (-3964505634451677631462702207721 : Int) * 2621440000000000000000000000000 * 549755813888 := by decide +kernel
      have he807 : N3.frac (-944147975078394245232233457721) 2621440000000000000000000000000 + N3.frac (-633414910607) 549755813888 = N3.frac (-3964505634451677631462702207721) 2621440000000000000000000000000 := N3.add he803 he804 he805 he806
      have he808 : (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))).hi = N3.frac (-3964505634451677631462702207721) 2621440000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he212 he796).trans he807
      have he809 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he810 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he811 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he812 : ((-247781602186790932660642105149 : Int) * 2000000000000000000000 + (1693147180559945309417 : Int) * 163840000000000000000000000000) * 163840000000000000000000000000 = (-109078985155320212913201465149 : Int) * 163840000000000000000000000000 * 2000000000000000000000 := by decide +kernel
      have he813 : N3.frac (-247781602186790932660642105149) 163840000000000000000000000000 + N3.frac (1693147180559945309417) 2000000000000000000000 = N3.frac (-109078985155320212913201465149) 163840000000000000000000000000 := N3.add he809 he810 he811 he812
      have he814 : (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)))).lo = N3.frac (-109078985155320212913201465149) 163840000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he802 he238).trans he813
      have he815 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he816 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he817 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he818 : ((-3964505634451677631462702207721 : Int) * 1000000000000000000000 + (846573590279972654709 : Int) * 2621440000000000000000000000000) * 2621440000000000000000000000000 = (-1745263761948146115502341247721 : Int) * 2621440000000000000000000000000 * 1000000000000000000000 := by decide +kernel
      have he819 : N3.frac (-3964505634451677631462702207721) 2621440000000000000000000000000 + N3.frac (846573590279972654709) 1000000000000000000000 = N3.frac (-1745263761948146115502341247721) 2621440000000000000000000000000 := N3.add he815 he816 he817 he818
      have he820 : (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)))).hi = N3.frac (-1745263761948146115502341247721) 2621440000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he808 he244).trans he819
      have he821 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he822 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he823 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he824 : ((-254334419683 : Int) * 2621440000000000000000000000000 - (-1745263761948146115502341247721 : Int) * 1099511627776) * 2621440000000000000000000000000 = (1138883252373732815941794372721 : Int) * 1099511627776 * 2621440000000000000000000000000 := by decide +kernel
      have he825 : N3.frac (-254334419683) 1099511627776 - N3.frac (-1745263761948146115502341247721) 2621440000000000000000000000000 = N3.frac (1138883252373732815941794372721) 2621440000000000000000000000000 := N3.sub he821 he822 he823 he824
      have he826 : (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))).lo = N3.frac (1138883252373732815941794372721) 2621440000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he778 he820).trans he825
      have he827 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he828 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he829 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he830 : ((-31791802457 : Int) * 163840000000000000000000000000 - (-109078985155320212913201465149 : Int) * 137438953472) * 163840000000000000000000000000 = (71180203310942695213006152649 : Int) * 137438953472 * 163840000000000000000000000000 := by decide +kernel
      have he831 : N3.frac (-31791802457) 137438953472 - N3.frac (-109078985155320212913201465149) 163840000000000000000000000000 = N3.frac (71180203310942695213006152649) 163840000000000000000000000000 := N3.sub he827 he828 he829 he830
      have he832 : (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))).hi = N3.frac (71180203310942695213006152649) 163840000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he784 he814).trans he831
      have he833 : (0 : Int) < 1 := by decide +kernel
      have he834 : (0 : Int) < 1 := by decide +kernel
      have he835 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he836 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he834 he833 he835)
      have he837 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))))).lo = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))).lo) := by simp only [QI.smul, if_pos he836]
      have he838 : (1 : Int) ≠ 0 := by decide +kernel
      have he839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he841 : (2 : Int) * (5700488030479563114563) * 68719476736000000000000 = (5700488030479563114563 : Int) * 1 * (137438953472000000000000) := by decide +kernel
      have he842 : N3.frac (2) 1 * N3.frac (5700488030479563114563) 137438953472000000000000 = N3.frac (5700488030479563114563) 68719476736000000000000 := N3.mul he838 he839 he840 he841
      have he843 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))))).lo = N3.frac (5700488030479563114563) 68719476736000000000000 := he837.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he574).trans he842)
      have he844 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))))).hi = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))).hi) := by simp only [QI.smul, if_pos he836]
      have he845 : (1 : Int) ≠ 0 := by decide +kernel
      have he846 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he847 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he848 : (2 : Int) * (5700488037087941938463) * 68719476736000000000000 = (5700488037087941938463 : Int) * 1 * (137438953472000000000000) := by decide +kernel
      have he849 : N3.frac (2) 1 * N3.frac (5700488037087941938463) 137438953472000000000000 = N3.frac (5700488037087941938463) 68719476736000000000000 := N3.mul he845 he846 he847 he848
      have he850 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g))))).hi = N3.frac (5700488037087941938463) 68719476736000000000000 := he844.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he580).trans he849)
      have he851 : (2621440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he852 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he853 : (83886080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he854 : ((1138883252373732815941794372721 : Int) * 68719476736000000000000 - (5700488037087941938463 : Int) * 2621440000000000000000000000000) * 83886080000000000000000000000000 = (29485660515061083486037078130197 : Int) * 2621440000000000000000000000000 * 68719476736000000000000 := by decide +kernel
      have he855 : N3.frac (1138883252373732815941794372721) 2621440000000000000000000000000 - N3.frac (5700488037087941938463) 68719476736000000000000 = N3.frac (29485660515061083486037078130197) 83886080000000000000000000000000 := N3.sub he851 he852 he853 he854
      have he856 : (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))).lo = N3.frac (29485660515061083486037078130197) 83886080000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he826 he850).trans he855
      have he857 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he858 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have he859 : (83886080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he860 : ((71180203310942695213006152649 : Int) * 68719476736000000000000 - (5700488030479563114563 : Int) * 163840000000000000000000000000) * 83886080000000000000000000000000 = (29485660542371162006477363046913 : Int) * 163840000000000000000000000000 * 68719476736000000000000 := by decide +kernel
      have he861 : N3.frac (71180203310942695213006152649) 163840000000000000000000000000 - N3.frac (5700488030479563114563) 68719476736000000000000 = N3.frac (29485660542371162006477363046913) 83886080000000000000000000000000 := N3.sub he857 he858 he859 he860
      have he862 : (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))).hi = N3.frac (29485660542371162006477363046913) 83886080000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he832 he843).trans he861
      have he863 : (83886080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he864 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have he865 : (31457280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he866 : ((29485660515061083486037078130197 : Int) * 41231686041600000000000 - (-1713305391748666688177 : Int) * 83886080000000000000000000000000) * 31457280000000000000000000000000 = (12364270971764747957789569582027 : Int) * 83886080000000000000000000000000 * 41231686041600000000000 := by decide +kernel
      have he867 : N3.frac (29485660515061083486037078130197) 83886080000000000000000000000000 - N3.frac (-1713305391748666688177) 41231686041600000000000 = N3.frac (12364270971764747957789569582027) 31457280000000000000000000000000 := N3.sub he863 he864 he865 he866
      have he868 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))).lo = N3.frac (12364270971764747957789569582027) 31457280000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he856 he748).trans he867
      have he869 : (83886080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he870 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he871 : (671088640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he872 : ((29485660542371162006477363046913 : Int) * 549755813888000000000000 - (-22844072051142538892231 : Int) * 83886080000000000000000000000000) * 671088640000000000000000000000000 = (263771114479524153097999324297179 : Int) * 83886080000000000000000000000000 * 549755813888000000000000 := by decide +kernel
      have he873 : N3.frac (29485660542371162006477363046913) 83886080000000000000000000000000 - N3.frac (-22844072051142538892231) 549755813888000000000000 = N3.frac (263771114479524153097999324297179) 671088640000000000000000000000000 := N3.sub he869 he870 he871 he872
      have he874 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))).hi = N3.frac (263771114479524153097999324297179) 671088640000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he862 he742).trans he873
      have he875 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he876 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he877 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he878 : ((4462013570425458314171 : Int) * 68719476736 - (-22011324679 : Int) * 51539607552000000000000) * 51539607552000000000000 = (20970507079675458314171 : Int) * 51539607552000000000000 * 68719476736 := by decide +kernel
      have he879 : N3.frac (4462013570425458314171) 51539607552000000000000 - N3.frac (-22011324679) 68719476736 = N3.frac (20970507079675458314171) 51539607552000000000000 := N3.sub he875 he876 he877 he878
      have he880 : (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)).lo = N3.frac (20970507079675458314171) 51539607552000000000000 := (congrArg₂ (fun x y : Rat => x - y) he155 he161).trans he879
      have he881 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he882 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he883 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he884 : ((8924027140935469454039 : Int) * 274877906944 - (-88045298729 : Int) * 103079215104000000000000) * 103079215104000000000000 = (41941014164310469454039 : Int) * 103079215104000000000000 * 274877906944 := by decide +kernel
      have he885 : N3.frac (8924027140935469454039) 103079215104000000000000 - N3.frac (-88045298729) 274877906944 = N3.frac (41941014164310469454039) 103079215104000000000000 := N3.sub he881 he882 he883 he884
      have he886 : (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)).hi = N3.frac (41941014164310469454039) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x - y) he156 he160).trans he885
      have he887 : (0 : Int) < 1 := by decide +kernel
      have he888 : (0 : Int) < 1 := by decide +kernel
      have he889 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he890 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he888 he887 he889)
      have he891 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v))).lo = ((2 : Rat)) * ((QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)).lo) := by simp only [QI.smul, if_pos he890]
      have he892 : (1 : Int) ≠ 0 := by decide +kernel
      have he893 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he894 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he895 : (2 : Int) * (20970507079675458314171) * 25769803776000000000000 = (20970507079675458314171 : Int) * 1 * (51539607552000000000000) := by decide +kernel
      have he896 : N3.frac (2) 1 * N3.frac (20970507079675458314171) 51539607552000000000000 = N3.frac (20970507079675458314171) 25769803776000000000000 := N3.mul he892 he893 he894 he895
      have he897 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v))).lo = N3.frac (20970507079675458314171) 25769803776000000000000 := he891.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he880).trans he896)
      have he898 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v))).hi = ((2 : Rat)) * ((QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)).hi) := by simp only [QI.smul, if_pos he890]
      have he899 : (1 : Int) ≠ 0 := by decide +kernel
      have he900 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he901 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he902 : (2 : Int) * (41941014164310469454039) * 51539607552000000000000 = (41941014164310469454039 : Int) * 1 * (103079215104000000000000) := by decide +kernel
      have he903 : N3.frac (2) 1 * N3.frac (41941014164310469454039) 103079215104000000000000 = N3.frac (41941014164310469454039) 51539607552000000000000 := N3.mul he899 he900 he901 he902
      have he904 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v))).hi = N3.frac (41941014164310469454039) 51539607552000000000000 := he898.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he886).trans he903)
      have he905 : (31457280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he906 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he907 : (62914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he908 : ((12364270971764747957789569582027 : Int) * 51539607552000000000000 - (41941014164310469454039 : Int) * 31457280000000000000000000000000) * 62914560000000000000000000000000 = (-26468985112513557617183312007821 : Int) * 31457280000000000000000000000000 * 51539607552000000000000 := by decide +kernel
      have he909 : N3.frac (12364270971764747957789569582027) 31457280000000000000000000000000 - N3.frac (41941014164310469454039) 51539607552000000000000 = N3.frac (-26468985112513557617183312007821) 62914560000000000000000000000000 := N3.sub he905 he906 he907 he908
      have he910 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)))).lo = N3.frac (-26468985112513557617183312007821) 62914560000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he868 he904).trans he909
      have he911 : (671088640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he912 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he913 : (2013265920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he914 : ((263771114479524153097999324297179 : Int) * 25769803776000000000000 - (20970507079675458314171 : Int) * 671088640000000000000000000000000) * 2013265920000000000000000000000000 = (-847007522161072721500611402108463 : Int) * 671088640000000000000000000000000 * 25769803776000000000000 := by decide +kernel
      have he915 : N3.frac (263771114479524153097999324297179) 671088640000000000000000000000000 - N3.frac (20970507079675458314171) 25769803776000000000000 = N3.frac (-847007522161072721500611402108463) 2013265920000000000000000000000000 := N3.sub he911 he912 he913 he914
      have he916 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)))).hi = N3.frac (-847007522161072721500611402108463) 2013265920000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he874 he897).trans he915
      have he917 : (q11EdgeEndpointPi082W).lo = N3.frac (-26468985112513557617183312007821) 62914560000000000000000000000000 := by simp only [q11EdgeEndpointPi082W, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he918 : (q11EdgeEndpointPi082W).hi = N3.frac (-847007522161072721500611402108463) 2013265920000000000000000000000000 := by simp only [q11EdgeEndpointPi082W, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      unfold q11QIFields082
      constructor
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)))).lo = (q11EdgeEndpointPi082W).lo
        exact he910.trans he917.symm
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P08.g)) (QI.sub (q11EdgeEndpointPi082E0.g) (q11EdgeEndpointPi082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpointPi082F00.g) (q11EdgeEndpointPi082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpointPi082P00.g) (q11EdgeEndpointPi082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpointPi082P01.g) (q11EdgeEndpointPi082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpointPi082P02.g) (q11EdgeEndpointPi082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpointPi082P03.g) (q11EdgeEndpointPi082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpointPi082P04.g) (q11EdgeEndpointPi082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpointPi082P05.g) (q11EdgeEndpointPi082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpointPi082P06.g) (q11EdgeEndpointPi082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpointPi082P07.g) (q11EdgeEndpointPi082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpointPi082F01.g) (q11EdgeEndpointPi082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpointPi082F02.g) (q11EdgeEndpointPi082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpointPi082F03.g) (q11EdgeEndpointPi082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpointPi082F04.g) (q11EdgeEndpointPi082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpointPi082FS48.v)))).hi = (q11EdgeEndpointPi082W).hi
        exact he916.trans he918.symm)
theorem q11EdgeEndpointPi082DCore_exact : q11DIcore q11EdgeEndpointPi082Xp q11EdgeEndpointPi082Yp q11EdgeEndpointPi082PE q11EdgeEndpointPi082FE q11EdgeEndpointPi082E0 q11EdgeEndpointPi082E2 q11LiteralEndpointPi082FS48 = q11EdgeEndpointPi082D := by
  exact q11DICore082_exact q11EdgeEndpointPi082Xp q11EdgeEndpointPi082Yp q11EdgeEndpointPi082PE q11EdgeEndpointPi082FE q11EdgeEndpointPi082E0 q11EdgeEndpointPi082E2 q11LiteralEndpointPi082FS48 q11EdgeGlobals082L11 q11EdgeEndpointPi082D
    q11EdgeGlobals082L11_eq (by
      have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div]
      have he2 : (QI.pt ((0 : Rat))).lo = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he3 : (QI.pt ((0 : Rat))).hi = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he4 : (1 / 2 : Rat) = N3.frac (1) 2 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he5 : (2 : Rat) = N3.frac (2) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he6 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he7 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he8 : (28 : Int) * 750000000000 = (7 : Int) * 3000000000000 := by decide +kernel
      have he9 : N3.frac 28 3000000000000 = N3.frac (7) 750000000000 := N3.eq he6 he7 he8
      have he10 : (28 : Rat) / 3000000000000 = N3.frac (7) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he9
      have he11 : (1 : Rat) / 8 = N3.frac (1) 8 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he12 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he13 : (1 : Int) ≠ 0 := by decide +kernel
      have he14 : (8 : Int) ≠ 0 := by decide +kernel
      have he15 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he16 : (7 : Int) * (8) * 93750000000 = (7 : Int) * 750000000000 * (1) := by decide +kernel
      have he17 : N3.frac (7) 750000000000 / N3.frac (1) 8 = N3.frac (7) 93750000000 := N3.div he12 he13 he14 he15 he16
      have he18 : (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (7) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he10 he11).trans he17
      have he19 : q11RhoPQ 0 = N3.frac (7) 93750000000 := by change (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he18
      have he20 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he21 : (1 : Int) ≠ 0 := by decide +kernel
      have he22 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he23 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he20 he21 he22
      have he24 : (0 : Rat) / 3000000000000 = N3.frac (0) 1 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he23
      have he25 : (1 : Int) ≠ 0 := by decide +kernel
      have he26 : (1 : Int) ≠ 0 := by decide +kernel
      have he27 : (8 : Int) ≠ 0 := by decide +kernel
      have he28 : (1 : Int) ≠ 0 := by decide +kernel
      have he29 : (0 : Int) * (8) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he30 : N3.frac (0) 1 / N3.frac (1) 8 = N3.frac (0) 1 := N3.div he25 he26 he27 he28 he29
      have he31 : (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he11).trans he30
      have he32 : q11RhoPQ 1 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he31
      have he33 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he34 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he35 : (107702656325 : Int) * 120000000000 = (4308106253 : Int) * 3000000000000 := by decide +kernel
      have he36 : N3.frac 107702656325 3000000000000 = N3.frac (4308106253) 120000000000 := N3.eq he33 he34 he35
      have he37 : (107702656325 : Rat) / 3000000000000 = N3.frac (4308106253) 120000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he36
      have he38 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he39 : (1 : Int) ≠ 0 := by decide +kernel
      have he40 : (8 : Int) ≠ 0 := by decide +kernel
      have he41 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he42 : (4308106253 : Int) * (8) * 15000000000 = (4308106253 : Int) * 120000000000 * (1) := by decide +kernel
      have he43 : N3.frac (4308106253) 120000000000 / N3.frac (1) 8 = N3.frac (4308106253) 15000000000 := N3.div he38 he39 he40 he41 he42
      have he44 : (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (4308106253) 15000000000 := (congrArg₂ (fun x y : Rat => x / y) he37 he11).trans he43
      have he45 : q11RhoPQ 2 = N3.frac (4308106253) 15000000000 := by change (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he44
      have he46 : (206939134529 : Rat) / 3000000000000 = N3.frac (206939134529) 3000000000000 := by simp only [zero_div, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he47 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he48 : (1 : Int) ≠ 0 := by decide +kernel
      have he49 : (8 : Int) ≠ 0 := by decide +kernel
      have he50 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he51 : (206939134529 : Int) * (8) * 375000000000 = (206939134529 : Int) * 3000000000000 * (1) := by decide +kernel
      have he52 : N3.frac (206939134529) 3000000000000 / N3.frac (1) 8 = N3.frac (206939134529) 375000000000 := N3.div he47 he48 he49 he50 he51
      have he53 : (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (206939134529) 375000000000 := (congrArg₂ (fun x y : Rat => x / y) he46 he11).trans he52
      have he54 : q11RhoPQ 3 = N3.frac (206939134529) 375000000000 := by change (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he53
      have he55 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he56 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he57 : (260854191850 : Int) * 60000000000 = (5217083837 : Int) * 3000000000000 := by decide +kernel
      have he58 : N3.frac 260854191850 3000000000000 = N3.frac (5217083837) 60000000000 := N3.eq he55 he56 he57
      have he59 : (260854191850 : Rat) / 3000000000000 = N3.frac (5217083837) 60000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he58
      have he60 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he61 : (1 : Int) ≠ 0 := by decide +kernel
      have he62 : (8 : Int) ≠ 0 := by decide +kernel
      have he63 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he64 : (5217083837 : Int) * (8) * 7500000000 = (5217083837 : Int) * 60000000000 * (1) := by decide +kernel
      have he65 : N3.frac (5217083837) 60000000000 / N3.frac (1) 8 = N3.frac (5217083837) 7500000000 := N3.div he60 he61 he62 he63 he64
      have he66 : (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (5217083837) 7500000000 := (congrArg₂ (fun x y : Rat => x / y) he59 he11).trans he65
      have he67 : q11RhoPQ 4 = N3.frac (5217083837) 7500000000 := by change (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he66
      have he68 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he69 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he70 : (321658806124 : Int) * 750000000000 = (80414701531 : Int) * 3000000000000 := by decide +kernel
      have he71 : N3.frac 321658806124 3000000000000 = N3.frac (80414701531) 750000000000 := N3.eq he68 he69 he70
      have he72 : (321658806124 : Rat) / 3000000000000 = N3.frac (80414701531) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he71
      have he73 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he74 : (1 : Int) ≠ 0 := by decide +kernel
      have he75 : (8 : Int) ≠ 0 := by decide +kernel
      have he76 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he77 : (80414701531 : Int) * (8) * 93750000000 = (80414701531 : Int) * 750000000000 * (1) := by decide +kernel
      have he78 : N3.frac (80414701531) 750000000000 / N3.frac (1) 8 = N3.frac (80414701531) 93750000000 := N3.div he73 he74 he75 he76 he77
      have he79 : (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (80414701531) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he72 he11).trans he78
      have he80 : q11RhoPQ 5 = N3.frac (80414701531) 93750000000 := by change (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he79
      have he81 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he82 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he83 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he84 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he81 he82 he83
      have he85 : (374999999996 : Rat) / 3000000000000 = N3.frac (93749999999) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he84
      have he86 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he87 : (1 : Int) ≠ 0 := by decide +kernel
      have he88 : (8 : Int) ≠ 0 := by decide +kernel
      have he89 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he90 : (93749999999 : Int) * (8) * 93750000000 = (93749999999 : Int) * 750000000000 * (1) := by decide +kernel
      have he91 : N3.frac (93749999999) 750000000000 / N3.frac (1) 8 = N3.frac (93749999999) 93750000000 := N3.div he86 he87 he88 he89 he90
      have he92 : (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (93749999999) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he85 he11).trans he91
      have he93 : q11RhoPQ 6 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he94 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he95 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he96 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he97 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he94 he95 he96
      have he98 : q11RhoPQ 7 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he99 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he100 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he101 : (2334546252656 : Int) * 187500000000 = (145909140791 : Int) * 3000000000000 := by decide +kernel
      have he102 : N3.frac 2334546252656 3000000000000 = N3.frac (145909140791) 187500000000 := N3.eq he99 he100 he101
      have he103 : (2334546252656 : Rat) / 3000000000000 = N3.frac (145909140791) 187500000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he102
      have he104 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he105 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he106 : (1 : Int) ≠ 0 := by decide +kernel
      have he107 : (1 : Int) ≠ 0 := by decide +kernel
      have he108 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he109 : (145909140791 : Int) * (1) * 187500000000 = (145909140791 : Int) * 187500000000 * (1) := by decide +kernel
      have he110 : N3.frac (145909140791) 187500000000 / N3.frac (1) 1 = N3.frac (145909140791) 187500000000 := N3.div he105 he106 he107 he108 he109
      have he111 : (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (145909140791) 187500000000 := (congrArg₂ (fun x y : Rat => x / y) he103 he104).trans he110
      have he112 : q11RhoFQ 0 = N3.frac (145909140791) 187500000000 := by change (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he111
      have he113 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he114 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he115 : (652078675810 : Int) * 300000000000 = (65207867581 : Int) * 3000000000000 := by decide +kernel
      have he116 : N3.frac 652078675810 3000000000000 = N3.frac (65207867581) 300000000000 := N3.eq he113 he114 he115
      have he117 : (652078675810 : Rat) / 3000000000000 = N3.frac (65207867581) 300000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he116
      have he118 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he119 : (1 : Int) ≠ 0 := by decide +kernel
      have he120 : (1 : Int) ≠ 0 := by decide +kernel
      have he121 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he122 : (65207867581 : Int) * (1) * 300000000000 = (65207867581 : Int) * 300000000000 * (1) := by decide +kernel
      have he123 : N3.frac (65207867581) 300000000000 / N3.frac (1) 1 = N3.frac (65207867581) 300000000000 := N3.div he118 he119 he120 he121 he122
      have he124 : (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (65207867581) 300000000000 := (congrArg₂ (fun x y : Rat => x / y) he117 he104).trans he123
      have he125 : q11RhoFQ 1 = N3.frac (65207867581) 300000000000 := by change (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he124
      have he126 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he127 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he128 : (13375071534 : Int) * 500000000000 = (2229178589 : Int) * 3000000000000 := by decide +kernel
      have he129 : N3.frac 13375071534 3000000000000 = N3.frac (2229178589) 500000000000 := N3.eq he126 he127 he128
      have he130 : (13375071534 : Rat) / 3000000000000 = N3.frac (2229178589) 500000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he129
      have he131 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he132 : (1 : Int) ≠ 0 := by decide +kernel
      have he133 : (1 : Int) ≠ 0 := by decide +kernel
      have he134 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he135 : (2229178589 : Int) * (1) * 500000000000 = (2229178589 : Int) * 500000000000 * (1) := by decide +kernel
      have he136 : N3.frac (2229178589) 500000000000 / N3.frac (1) 1 = N3.frac (2229178589) 500000000000 := N3.div he131 he132 he133 he134 he135
      have he137 : (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (2229178589) 500000000000 := (congrArg₂ (fun x y : Rat => x / y) he130 he104).trans he136
      have he138 : q11RhoFQ 2 = N3.frac (2229178589) 500000000000 := by change (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he137
      have he139 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he140 : (1 : Int) ≠ 0 := by decide +kernel
      have he141 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he142 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he139 he140 he141
      have he143 : (1 : Int) ≠ 0 := by decide +kernel
      have he144 : (1 : Int) ≠ 0 := by decide +kernel
      have he145 : (1 : Int) ≠ 0 := by decide +kernel
      have he146 : (1 : Int) ≠ 0 := by decide +kernel
      have he147 : (0 : Int) * (1) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he148 : N3.frac (0) 1 / N3.frac (1) 1 = N3.frac (0) 1 := N3.div he143 he144 he145 he146 he147
      have he149 : (((0 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he104).trans he148
      have he150 : q11RhoFQ 3 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he149
      have he151 : (q11EdgeGlobals082L11).lo = N3.frac (1257187716482548928405104471) 524288000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he152 : (q11EdgeGlobals082L11).hi = N3.frac (157148464642155793327314923) 65536000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he153 : (q11EdgeGlobals082L2).lo = N3.frac (693147180559945309417) 1000000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he154 : (q11EdgeGlobals082L2).hi = N3.frac (346573590279972654709) 500000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he155 : (q11EdgeGlobals082MLC).lo = N3.frac (4462013570425458314171) 51539607552000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he156 : (q11EdgeGlobals082MLC).hi = N3.frac (8924027140935469454039) 103079215104000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he157 : q11EdgeEndpointPi082X = N3.frac (-751) 5000 := by simp only [q11EdgeEndpointPi082X, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he158 : q11EdgeEndpointPi082Xp = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082Xp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he159 : q11EdgeEndpointPi082Yp = N3.frac (-229) 200 := by simp only [q11EdgeEndpointPi082Yp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he160 : (q11LiteralEndpointPi082FS48.d).lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he161 : (q11LiteralEndpointPi082FS48.d).hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he162 : (q11EdgeEndpointPi082P00.l).lo = N3.frac (-2013845391401) 2199023255552 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he163 : (q11EdgeEndpointPi082P00.l).hi = N3.frac (-2013845391393) 2199023255552 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he164 : (0 : Int) < 1 := by decide +kernel
      have he165 : (0 : Int) < 1 := by decide +kernel
      have he166 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he167 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he165 he164 he166)
      have he168 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P00.l).lo) := by simp only [QI.smul, if_pos he167]
      have he169 : (1 : Int) ≠ 0 := by decide +kernel
      have he170 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he171 : (1 : Int) ≠ 0 := by decide +kernel
      have he172 : (0 : Int) * (-2013845391401) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he173 : N3.frac (0) 1 * N3.frac (-2013845391401) 2199023255552 = N3.frac (0) 1 := N3.mul he169 he170 he171 he172
      have he174 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)).lo = N3.frac (0) 1 := he168.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he162).trans he173)
      have he175 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P00.l).hi) := by simp only [QI.smul, if_pos he167]
      have he176 : (1 : Int) ≠ 0 := by decide +kernel
      have he177 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he178 : (1 : Int) ≠ 0 := by decide +kernel
      have he179 : (0 : Int) * (-2013845391393) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he180 : N3.frac (0) 1 * N3.frac (-2013845391393) 2199023255552 = N3.frac (0) 1 := N3.mul he176 he177 he178 he179
      have he181 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)).hi = N3.frac (0) 1 := he175.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he163).trans he180)
      have he182 : (q11EdgeEndpointPi082P00.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he183 : (q11EdgeEndpointPi082P00.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he184 : (0 : Int) < 200 := by decide +kernel
      have he185 : (0 : Int) < 1 := by decide +kernel
      have he186 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he187 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he184 he185 he186)
      have he188 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he187
      have he189 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P00.a).hi) := by simp only [QI.smul, if_neg he188]
      have he190 : (200 : Int) ≠ 0 := by decide +kernel
      have he191 : (1 : Int) ≠ 0 := by decide +kernel
      have he192 : (1 : Int) ≠ 0 := by decide +kernel
      have he193 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he194 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he190 he191 he192 he193
      have he195 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a)).lo = N3.frac (0) 1 := he189.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he183).trans he194)
      have he196 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P00.a).lo) := by simp only [QI.smul, if_neg he188]
      have he197 : (200 : Int) ≠ 0 := by decide +kernel
      have he198 : (1 : Int) ≠ 0 := by decide +kernel
      have he199 : (1 : Int) ≠ 0 := by decide +kernel
      have he200 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he201 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he197 he198 he199 he200
      have he202 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a)).hi = N3.frac (0) 1 := he196.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he182).trans he201)
      have he203 : (1 : Int) ≠ 0 := by decide +kernel
      have he204 : (1 : Int) ≠ 0 := by decide +kernel
      have he205 : (1 : Int) ≠ 0 := by decide +kernel
      have he206 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he207 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he203 he204 he205 he206
      have he208 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he174 he195).trans he207
      have he209 : (1 : Int) ≠ 0 := by decide +kernel
      have he210 : (1 : Int) ≠ 0 := by decide +kernel
      have he211 : (1 : Int) ≠ 0 := by decide +kernel
      have he212 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he213 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he209 he210 he211 he212
      have he214 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he181 he202).trans he213
      have he215 : (q11EdgeEndpointPi082P01.l).lo = N3.frac (-708059250151) 1099511627776 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he216 : (q11EdgeEndpointPi082P01.l).hi = N3.frac (-354029625075) 549755813888 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he217 : (0 : Int) < 1 := by decide +kernel
      have he218 : (0 : Int) < 1 := by decide +kernel
      have he219 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he220 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he218 he217 he219)
      have he221 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P01.l).lo) := by simp only [QI.smul, if_pos he220]
      have he222 : (1 : Int) ≠ 0 := by decide +kernel
      have he223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he224 : (1 : Int) ≠ 0 := by decide +kernel
      have he225 : (0 : Int) * (-708059250151) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he226 : N3.frac (0) 1 * N3.frac (-708059250151) 1099511627776 = N3.frac (0) 1 := N3.mul he222 he223 he224 he225
      have he227 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)).lo = N3.frac (0) 1 := he221.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he215).trans he226)
      have he228 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P01.l).hi) := by simp only [QI.smul, if_pos he220]
      have he229 : (1 : Int) ≠ 0 := by decide +kernel
      have he230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he231 : (1 : Int) ≠ 0 := by decide +kernel
      have he232 : (0 : Int) * (-354029625075) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he233 : N3.frac (0) 1 * N3.frac (-354029625075) 549755813888 = N3.frac (0) 1 := N3.mul he229 he230 he231 he232
      have he234 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)).hi = N3.frac (0) 1 := he228.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he216).trans he233)
      have he235 : (q11EdgeEndpointPi082P01.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he236 : (q11EdgeEndpointPi082P01.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he237 : (0 : Int) < 200 := by decide +kernel
      have he238 : (0 : Int) < 1 := by decide +kernel
      have he239 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he240 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he237 he238 he239)
      have he241 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he240
      have he242 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P01.a).hi) := by simp only [QI.smul, if_neg he241]
      have he243 : (200 : Int) ≠ 0 := by decide +kernel
      have he244 : (1 : Int) ≠ 0 := by decide +kernel
      have he245 : (1 : Int) ≠ 0 := by decide +kernel
      have he246 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he247 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he243 he244 he245 he246
      have he248 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)).lo = N3.frac (0) 1 := he242.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he236).trans he247)
      have he249 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P01.a).lo) := by simp only [QI.smul, if_neg he241]
      have he250 : (200 : Int) ≠ 0 := by decide +kernel
      have he251 : (1 : Int) ≠ 0 := by decide +kernel
      have he252 : (1 : Int) ≠ 0 := by decide +kernel
      have he253 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he254 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he250 he251 he252 he253
      have he255 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)).hi = N3.frac (0) 1 := he249.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he235).trans he254)
      have he256 : (1 : Int) ≠ 0 := by decide +kernel
      have he257 : (1 : Int) ≠ 0 := by decide +kernel
      have he258 : (1 : Int) ≠ 0 := by decide +kernel
      have he259 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he260 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he256 he257 he258 he259
      have he261 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he227 he248).trans he260
      have he262 : (1 : Int) ≠ 0 := by decide +kernel
      have he263 : (1 : Int) ≠ 0 := by decide +kernel
      have he264 : (1 : Int) ≠ 0 := by decide +kernel
      have he265 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he266 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he262 he263 he264 he265
      have he267 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he234 he255).trans he266
      have he268 : (q11EdgeEndpointPi082P02.l).lo = N3.frac (-946625132117) 2199023255552 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he269 : (q11EdgeEndpointPi082P02.l).hi = N3.frac (-473312566057) 1099511627776 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he270 : (0 : Int) < 1 := by decide +kernel
      have he271 : (0 : Int) < 1 := by decide +kernel
      have he272 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he273 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he271 he270 he272)
      have he274 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P02.l).lo) := by simp only [QI.smul, if_pos he273]
      have he275 : (1 : Int) ≠ 0 := by decide +kernel
      have he276 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he277 : (1 : Int) ≠ 0 := by decide +kernel
      have he278 : (0 : Int) * (-946625132117) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he279 : N3.frac (0) 1 * N3.frac (-946625132117) 2199023255552 = N3.frac (0) 1 := N3.mul he275 he276 he277 he278
      have he280 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)).lo = N3.frac (0) 1 := he274.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he268).trans he279)
      have he281 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P02.l).hi) := by simp only [QI.smul, if_pos he273]
      have he282 : (1 : Int) ≠ 0 := by decide +kernel
      have he283 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he284 : (1 : Int) ≠ 0 := by decide +kernel
      have he285 : (0 : Int) * (-473312566057) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he286 : N3.frac (0) 1 * N3.frac (-473312566057) 1099511627776 = N3.frac (0) 1 := N3.mul he282 he283 he284 he285
      have he287 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)).hi = N3.frac (0) 1 := he281.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he269).trans he286)
      have he288 : (q11EdgeEndpointPi082P02.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he289 : (q11EdgeEndpointPi082P02.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he290 : (0 : Int) < 200 := by decide +kernel
      have he291 : (0 : Int) < 1 := by decide +kernel
      have he292 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he293 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he290 he291 he292)
      have he294 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he293
      have he295 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P02.a).hi) := by simp only [QI.smul, if_neg he294]
      have he296 : (200 : Int) ≠ 0 := by decide +kernel
      have he297 : (1 : Int) ≠ 0 := by decide +kernel
      have he298 : (1 : Int) ≠ 0 := by decide +kernel
      have he299 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he300 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he296 he297 he298 he299
      have he301 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)).lo = N3.frac (0) 1 := he295.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he289).trans he300)
      have he302 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P02.a).lo) := by simp only [QI.smul, if_neg he294]
      have he303 : (200 : Int) ≠ 0 := by decide +kernel
      have he304 : (1 : Int) ≠ 0 := by decide +kernel
      have he305 : (1 : Int) ≠ 0 := by decide +kernel
      have he306 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he307 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he303 he304 he305 he306
      have he308 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)).hi = N3.frac (0) 1 := he302.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he288).trans he307)
      have he309 : (1 : Int) ≠ 0 := by decide +kernel
      have he310 : (1 : Int) ≠ 0 := by decide +kernel
      have he311 : (1 : Int) ≠ 0 := by decide +kernel
      have he312 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he313 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he309 he310 he311 he312
      have he314 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he280 he301).trans he313
      have he315 : (1 : Int) ≠ 0 := by decide +kernel
      have he316 : (1 : Int) ≠ 0 := by decide +kernel
      have he317 : (1 : Int) ≠ 0 := by decide +kernel
      have he318 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he319 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he315 he316 he317 he318
      have he320 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he287 he308).trans he319
      have he321 : (q11EdgeEndpointPi082P03.l).lo = N3.frac (-279973283967) 1099511627776 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he322 : (q11EdgeEndpointPi082P03.l).hi = N3.frac (-139986641983) 549755813888 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he323 : (0 : Int) < 1 := by decide +kernel
      have he324 : (0 : Int) < 1 := by decide +kernel
      have he325 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he326 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he324 he323 he325)
      have he327 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P03.l).lo) := by simp only [QI.smul, if_pos he326]
      have he328 : (1 : Int) ≠ 0 := by decide +kernel
      have he329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he330 : (1 : Int) ≠ 0 := by decide +kernel
      have he331 : (0 : Int) * (-279973283967) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he332 : N3.frac (0) 1 * N3.frac (-279973283967) 1099511627776 = N3.frac (0) 1 := N3.mul he328 he329 he330 he331
      have he333 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)).lo = N3.frac (0) 1 := he327.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he321).trans he332)
      have he334 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P03.l).hi) := by simp only [QI.smul, if_pos he326]
      have he335 : (1 : Int) ≠ 0 := by decide +kernel
      have he336 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he337 : (1 : Int) ≠ 0 := by decide +kernel
      have he338 : (0 : Int) * (-139986641983) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he339 : N3.frac (0) 1 * N3.frac (-139986641983) 549755813888 = N3.frac (0) 1 := N3.mul he335 he336 he337 he338
      have he340 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)).hi = N3.frac (0) 1 := he334.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he322).trans he339)
      have he341 : (q11EdgeEndpointPi082P03.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he342 : (q11EdgeEndpointPi082P03.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he343 : (0 : Int) < 200 := by decide +kernel
      have he344 : (0 : Int) < 1 := by decide +kernel
      have he345 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he346 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he343 he344 he345)
      have he347 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he346
      have he348 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P03.a).hi) := by simp only [QI.smul, if_neg he347]
      have he349 : (200 : Int) ≠ 0 := by decide +kernel
      have he350 : (1 : Int) ≠ 0 := by decide +kernel
      have he351 : (1 : Int) ≠ 0 := by decide +kernel
      have he352 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he353 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he349 he350 he351 he352
      have he354 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)).lo = N3.frac (0) 1 := he348.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he342).trans he353)
      have he355 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P03.a).lo) := by simp only [QI.smul, if_neg he347]
      have he356 : (200 : Int) ≠ 0 := by decide +kernel
      have he357 : (1 : Int) ≠ 0 := by decide +kernel
      have he358 : (1 : Int) ≠ 0 := by decide +kernel
      have he359 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he360 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he356 he357 he358 he359
      have he361 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)).hi = N3.frac (0) 1 := he355.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he341).trans he360)
      have he362 : (1 : Int) ≠ 0 := by decide +kernel
      have he363 : (1 : Int) ≠ 0 := by decide +kernel
      have he364 : (1 : Int) ≠ 0 := by decide +kernel
      have he365 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he366 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he362 he363 he364 he365
      have he367 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he333 he354).trans he366
      have he368 : (1 : Int) ≠ 0 := by decide +kernel
      have he369 : (1 : Int) ≠ 0 := by decide +kernel
      have he370 : (1 : Int) ≠ 0 := by decide +kernel
      have he371 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he372 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he368 he369 he370 he371
      have he373 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he340 he361).trans he372
      have he374 : (q11EdgeEndpointPi082P04.l).lo = N3.frac (-57800401651) 549755813888 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he375 : (q11EdgeEndpointPi082P04.l).hi = N3.frac (-231201606601) 2199023255552 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he376 : (0 : Int) < 1 := by decide +kernel
      have he377 : (0 : Int) < 1 := by decide +kernel
      have he378 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he379 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he377 he376 he378)
      have he380 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P04.l).lo) := by simp only [QI.smul, if_pos he379]
      have he381 : (1 : Int) ≠ 0 := by decide +kernel
      have he382 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he383 : (1 : Int) ≠ 0 := by decide +kernel
      have he384 : (0 : Int) * (-57800401651) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he385 : N3.frac (0) 1 * N3.frac (-57800401651) 549755813888 = N3.frac (0) 1 := N3.mul he381 he382 he383 he384
      have he386 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)).lo = N3.frac (0) 1 := he380.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he374).trans he385)
      have he387 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P04.l).hi) := by simp only [QI.smul, if_pos he379]
      have he388 : (1 : Int) ≠ 0 := by decide +kernel
      have he389 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he390 : (1 : Int) ≠ 0 := by decide +kernel
      have he391 : (0 : Int) * (-231201606601) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he392 : N3.frac (0) 1 * N3.frac (-231201606601) 2199023255552 = N3.frac (0) 1 := N3.mul he388 he389 he390 he391
      have he393 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)).hi = N3.frac (0) 1 := he387.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he375).trans he392)
      have he394 : (q11EdgeEndpointPi082P04.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he395 : (q11EdgeEndpointPi082P04.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he396 : (0 : Int) < 200 := by decide +kernel
      have he397 : (0 : Int) < 1 := by decide +kernel
      have he398 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he399 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he396 he397 he398)
      have he400 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he399
      have he401 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P04.a).hi) := by simp only [QI.smul, if_neg he400]
      have he402 : (200 : Int) ≠ 0 := by decide +kernel
      have he403 : (1 : Int) ≠ 0 := by decide +kernel
      have he404 : (1 : Int) ≠ 0 := by decide +kernel
      have he405 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he406 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he402 he403 he404 he405
      have he407 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)).lo = N3.frac (0) 1 := he401.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he395).trans he406)
      have he408 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P04.a).lo) := by simp only [QI.smul, if_neg he400]
      have he409 : (200 : Int) ≠ 0 := by decide +kernel
      have he410 : (1 : Int) ≠ 0 := by decide +kernel
      have he411 : (1 : Int) ≠ 0 := by decide +kernel
      have he412 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he413 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he409 he410 he411 he412
      have he414 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)).hi = N3.frac (0) 1 := he408.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he394).trans he413)
      have he415 : (1 : Int) ≠ 0 := by decide +kernel
      have he416 : (1 : Int) ≠ 0 := by decide +kernel
      have he417 : (1 : Int) ≠ 0 := by decide +kernel
      have he418 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he419 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he415 he416 he417 he418
      have he420 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he386 he407).trans he419
      have he421 : (1 : Int) ≠ 0 := by decide +kernel
      have he422 : (1 : Int) ≠ 0 := by decide +kernel
      have he423 : (1 : Int) ≠ 0 := by decide +kernel
      have he424 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he425 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he421 he422 he423 he424
      have he426 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he393 he414).trans he425
      have he427 : (q11EdgeEndpointPi082P05.l).lo = N3.frac (54728665179) 2199023255552 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he428 : (q11EdgeEndpointPi082P05.l).hi = N3.frac (54728665181) 2199023255552 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he429 : (0 : Int) < 1 := by decide +kernel
      have he430 : (0 : Int) < 1 := by decide +kernel
      have he431 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he432 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he430 he429 he431)
      have he433 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P05.l).lo) := by simp only [QI.smul, if_pos he432]
      have he434 : (1 : Int) ≠ 0 := by decide +kernel
      have he435 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he436 : (1 : Int) ≠ 0 := by decide +kernel
      have he437 : (0 : Int) * (54728665179) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he438 : N3.frac (0) 1 * N3.frac (54728665179) 2199023255552 = N3.frac (0) 1 := N3.mul he434 he435 he436 he437
      have he439 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)).lo = N3.frac (0) 1 := he433.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he427).trans he438)
      have he440 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P05.l).hi) := by simp only [QI.smul, if_pos he432]
      have he441 : (1 : Int) ≠ 0 := by decide +kernel
      have he442 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he443 : (1 : Int) ≠ 0 := by decide +kernel
      have he444 : (0 : Int) * (54728665181) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he445 : N3.frac (0) 1 * N3.frac (54728665181) 2199023255552 = N3.frac (0) 1 := N3.mul he441 he442 he443 he444
      have he446 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)).hi = N3.frac (0) 1 := he440.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he428).trans he445)
      have he447 : (q11EdgeEndpointPi082P05.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he448 : (q11EdgeEndpointPi082P05.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he449 : (0 : Int) < 200 := by decide +kernel
      have he450 : (0 : Int) < 1 := by decide +kernel
      have he451 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he452 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he449 he450 he451)
      have he453 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he452
      have he454 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P05.a).hi) := by simp only [QI.smul, if_neg he453]
      have he455 : (200 : Int) ≠ 0 := by decide +kernel
      have he456 : (1 : Int) ≠ 0 := by decide +kernel
      have he457 : (1 : Int) ≠ 0 := by decide +kernel
      have he458 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he459 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he455 he456 he457 he458
      have he460 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)).lo = N3.frac (0) 1 := he454.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he448).trans he459)
      have he461 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P05.a).lo) := by simp only [QI.smul, if_neg he453]
      have he462 : (200 : Int) ≠ 0 := by decide +kernel
      have he463 : (1 : Int) ≠ 0 := by decide +kernel
      have he464 : (1 : Int) ≠ 0 := by decide +kernel
      have he465 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he466 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he462 he463 he464 he465
      have he467 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)).hi = N3.frac (0) 1 := he461.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he447).trans he466)
      have he468 : (1 : Int) ≠ 0 := by decide +kernel
      have he469 : (1 : Int) ≠ 0 := by decide +kernel
      have he470 : (1 : Int) ≠ 0 := by decide +kernel
      have he471 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he472 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he468 he469 he470 he471
      have he473 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he439 he460).trans he472
      have he474 : (1 : Int) ≠ 0 := by decide +kernel
      have he475 : (1 : Int) ≠ 0 := by decide +kernel
      have he476 : (1 : Int) ≠ 0 := by decide +kernel
      have he477 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he478 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he474 he475 he476 he477
      have he479 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he446 he467).trans he478
      have he480 : (q11EdgeEndpointPi082P06.l).lo = N3.frac (307722167081) 2199023255552 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he481 : (q11EdgeEndpointPi082P06.l).hi = N3.frac (76930541779) 549755813888 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he482 : (0 : Int) < 1 := by decide +kernel
      have he483 : (0 : Int) < 1 := by decide +kernel
      have he484 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he485 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he483 he482 he484)
      have he486 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P06.l).lo) := by simp only [QI.smul, if_pos he485]
      have he487 : (1 : Int) ≠ 0 := by decide +kernel
      have he488 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he489 : (1 : Int) ≠ 0 := by decide +kernel
      have he490 : (0 : Int) * (307722167081) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he491 : N3.frac (0) 1 * N3.frac (307722167081) 2199023255552 = N3.frac (0) 1 := N3.mul he487 he488 he489 he490
      have he492 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)).lo = N3.frac (0) 1 := he486.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he480).trans he491)
      have he493 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P06.l).hi) := by simp only [QI.smul, if_pos he485]
      have he494 : (1 : Int) ≠ 0 := by decide +kernel
      have he495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he496 : (1 : Int) ≠ 0 := by decide +kernel
      have he497 : (0 : Int) * (76930541779) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he498 : N3.frac (0) 1 * N3.frac (76930541779) 549755813888 = N3.frac (0) 1 := N3.mul he494 he495 he496 he497
      have he499 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)).hi = N3.frac (0) 1 := he493.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he481).trans he498)
      have he500 : (q11EdgeEndpointPi082P06.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he501 : (q11EdgeEndpointPi082P06.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he502 : (0 : Int) < 200 := by decide +kernel
      have he503 : (0 : Int) < 1 := by decide +kernel
      have he504 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he505 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he502 he503 he504)
      have he506 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he505
      have he507 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P06.a).hi) := by simp only [QI.smul, if_neg he506]
      have he508 : (200 : Int) ≠ 0 := by decide +kernel
      have he509 : (1 : Int) ≠ 0 := by decide +kernel
      have he510 : (1 : Int) ≠ 0 := by decide +kernel
      have he511 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he512 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he508 he509 he510 he511
      have he513 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)).lo = N3.frac (0) 1 := he507.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he501).trans he512)
      have he514 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P06.a).lo) := by simp only [QI.smul, if_neg he506]
      have he515 : (200 : Int) ≠ 0 := by decide +kernel
      have he516 : (1 : Int) ≠ 0 := by decide +kernel
      have he517 : (1 : Int) ≠ 0 := by decide +kernel
      have he518 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he519 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he515 he516 he517 he518
      have he520 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)).hi = N3.frac (0) 1 := he514.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he500).trans he519)
      have he521 : (1 : Int) ≠ 0 := by decide +kernel
      have he522 : (1 : Int) ≠ 0 := by decide +kernel
      have he523 : (1 : Int) ≠ 0 := by decide +kernel
      have he524 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he525 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he521 he522 he523 he524
      have he526 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he492 he513).trans he525
      have he527 : (1 : Int) ≠ 0 := by decide +kernel
      have he528 : (1 : Int) ≠ 0 := by decide +kernel
      have he529 : (1 : Int) ≠ 0 := by decide +kernel
      have he530 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he531 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he527 he528 he529 he530
      have he532 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he499 he520).trans he531
      have he533 : (q11EdgeEndpointPi082P07.l).lo = N3.frac (267294607191) 1099511627776 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he534 : (q11EdgeEndpointPi082P07.l).hi = N3.frac (534589214385) 2199023255552 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he535 : (0 : Int) < 1 := by decide +kernel
      have he536 : (0 : Int) < 1 := by decide +kernel
      have he537 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he538 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he536 he535 he537)
      have he539 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P07.l).lo) := by simp only [QI.smul, if_pos he538]
      have he540 : (1 : Int) ≠ 0 := by decide +kernel
      have he541 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he542 : (1 : Int) ≠ 0 := by decide +kernel
      have he543 : (0 : Int) * (267294607191) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he544 : N3.frac (0) 1 * N3.frac (267294607191) 1099511627776 = N3.frac (0) 1 := N3.mul he540 he541 he542 he543
      have he545 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)).lo = N3.frac (0) 1 := he539.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he533).trans he544)
      have he546 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P07.l).hi) := by simp only [QI.smul, if_pos he538]
      have he547 : (1 : Int) ≠ 0 := by decide +kernel
      have he548 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he549 : (1 : Int) ≠ 0 := by decide +kernel
      have he550 : (0 : Int) * (534589214385) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he551 : N3.frac (0) 1 * N3.frac (534589214385) 2199023255552 = N3.frac (0) 1 := N3.mul he547 he548 he549 he550
      have he552 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)).hi = N3.frac (0) 1 := he546.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he534).trans he551)
      have he553 : (q11EdgeEndpointPi082P07.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he554 : (q11EdgeEndpointPi082P07.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he555 : (0 : Int) < 200 := by decide +kernel
      have he556 : (0 : Int) < 1 := by decide +kernel
      have he557 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he558 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he555 he556 he557)
      have he559 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he558
      have he560 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P07.a).hi) := by simp only [QI.smul, if_neg he559]
      have he561 : (200 : Int) ≠ 0 := by decide +kernel
      have he562 : (1 : Int) ≠ 0 := by decide +kernel
      have he563 : (1 : Int) ≠ 0 := by decide +kernel
      have he564 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he565 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he561 he562 he563 he564
      have he566 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)).lo = N3.frac (0) 1 := he560.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he554).trans he565)
      have he567 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P07.a).lo) := by simp only [QI.smul, if_neg he559]
      have he568 : (200 : Int) ≠ 0 := by decide +kernel
      have he569 : (1 : Int) ≠ 0 := by decide +kernel
      have he570 : (1 : Int) ≠ 0 := by decide +kernel
      have he571 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he572 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he568 he569 he570 he571
      have he573 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)).hi = N3.frac (0) 1 := he567.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he553).trans he572)
      have he574 : (1 : Int) ≠ 0 := by decide +kernel
      have he575 : (1 : Int) ≠ 0 := by decide +kernel
      have he576 : (1 : Int) ≠ 0 := by decide +kernel
      have he577 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he578 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he574 he575 he576 he577
      have he579 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he545 he566).trans he578
      have he580 : (1 : Int) ≠ 0 := by decide +kernel
      have he581 : (1 : Int) ≠ 0 := by decide +kernel
      have he582 : (1 : Int) ≠ 0 := by decide +kernel
      have he583 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he584 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he580 he581 he582 he583
      have he585 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he552 he573).trans he584
      have he586 : (q11EdgeEndpointPi082P08.l).lo = N3.frac (740224396919) 2199023255552 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he587 : (q11EdgeEndpointPi082P08.l).hi = N3.frac (740224396921) 2199023255552 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he588 : (0 : Int) < 1 := by decide +kernel
      have he589 : (0 : Int) < 1 := by decide +kernel
      have he590 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he591 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he589 he588 he590)
      have he592 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P08.l).lo) := by simp only [QI.smul, if_pos he591]
      have he593 : (1 : Int) ≠ 0 := by decide +kernel
      have he594 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he595 : (1 : Int) ≠ 0 := by decide +kernel
      have he596 : (0 : Int) * (740224396919) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he597 : N3.frac (0) 1 * N3.frac (740224396919) 2199023255552 = N3.frac (0) 1 := N3.mul he593 he594 he595 he596
      have he598 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)).lo = N3.frac (0) 1 := he592.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he586).trans he597)
      have he599 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082P08.l).hi) := by simp only [QI.smul, if_pos he591]
      have he600 : (1 : Int) ≠ 0 := by decide +kernel
      have he601 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he602 : (1 : Int) ≠ 0 := by decide +kernel
      have he603 : (0 : Int) * (740224396921) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he604 : N3.frac (0) 1 * N3.frac (740224396921) 2199023255552 = N3.frac (0) 1 := N3.mul he600 he601 he602 he603
      have he605 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)).hi = N3.frac (0) 1 := he599.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he587).trans he604)
      have he606 : (q11EdgeEndpointPi082P08.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he607 : (q11EdgeEndpointPi082P08.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he608 : (0 : Int) < 200 := by decide +kernel
      have he609 : (0 : Int) < 1 := by decide +kernel
      have he610 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he611 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he608 he609 he610)
      have he612 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he611
      have he613 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P08.a).hi) := by simp only [QI.smul, if_neg he612]
      have he614 : (200 : Int) ≠ 0 := by decide +kernel
      have he615 : (1 : Int) ≠ 0 := by decide +kernel
      have he616 : (1 : Int) ≠ 0 := by decide +kernel
      have he617 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he618 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he614 he615 he616 he617
      have he619 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)).lo = N3.frac (0) 1 := he613.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he607).trans he618)
      have he620 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082P08.a).lo) := by simp only [QI.smul, if_neg he612]
      have he621 : (200 : Int) ≠ 0 := by decide +kernel
      have he622 : (1 : Int) ≠ 0 := by decide +kernel
      have he623 : (1 : Int) ≠ 0 := by decide +kernel
      have he624 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he625 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he621 he622 he623 he624
      have he626 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)).hi = N3.frac (0) 1 := he620.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he606).trans he625)
      have he627 : (1 : Int) ≠ 0 := by decide +kernel
      have he628 : (1 : Int) ≠ 0 := by decide +kernel
      have he629 : (1 : Int) ≠ 0 := by decide +kernel
      have he630 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he631 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he627 he628 he629 he630
      have he632 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he598 he619).trans he631
      have he633 : (1 : Int) ≠ 0 := by decide +kernel
      have he634 : (1 : Int) ≠ 0 := by decide +kernel
      have he635 : (1 : Int) ≠ 0 := by decide +kernel
      have he636 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he637 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he633 he634 he635 he636
      have he638 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he605 he626).trans he637
      have he639 : (q11EdgeEndpointPi082F00.l).lo = N3.frac (-2309840209845) 2199023255552 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he640 : (q11EdgeEndpointPi082F00.l).hi = N3.frac (-2309840209843) 2199023255552 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he641 : (0 : Int) < 1 := by decide +kernel
      have he642 : (0 : Int) < 1 := by decide +kernel
      have he643 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he644 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he642 he641 he643)
      have he645 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F00.l).lo) := by simp only [QI.smul, if_pos he644]
      have he646 : (1 : Int) ≠ 0 := by decide +kernel
      have he647 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he648 : (1 : Int) ≠ 0 := by decide +kernel
      have he649 : (0 : Int) * (-2309840209845) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he650 : N3.frac (0) 1 * N3.frac (-2309840209845) 2199023255552 = N3.frac (0) 1 := N3.mul he646 he647 he648 he649
      have he651 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)).lo = N3.frac (0) 1 := he645.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he639).trans he650)
      have he652 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F00.l).hi) := by simp only [QI.smul, if_pos he644]
      have he653 : (1 : Int) ≠ 0 := by decide +kernel
      have he654 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he655 : (1 : Int) ≠ 0 := by decide +kernel
      have he656 : (0 : Int) * (-2309840209843) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he657 : N3.frac (0) 1 * N3.frac (-2309840209843) 2199023255552 = N3.frac (0) 1 := N3.mul he653 he654 he655 he656
      have he658 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)).hi = N3.frac (0) 1 := he652.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he640).trans he657)
      have he659 : (q11EdgeEndpointPi082F00.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he660 : (q11EdgeEndpointPi082F00.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he661 : (0 : Int) < 200 := by decide +kernel
      have he662 : (0 : Int) < 1 := by decide +kernel
      have he663 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he664 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he661 he662 he663)
      have he665 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he664
      have he666 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F00.a).hi) := by simp only [QI.smul, if_neg he665]
      have he667 : (200 : Int) ≠ 0 := by decide +kernel
      have he668 : (1 : Int) ≠ 0 := by decide +kernel
      have he669 : (1 : Int) ≠ 0 := by decide +kernel
      have he670 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he671 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he667 he668 he669 he670
      have he672 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)).lo = N3.frac (0) 1 := he666.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he660).trans he671)
      have he673 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F00.a).lo) := by simp only [QI.smul, if_neg he665]
      have he674 : (200 : Int) ≠ 0 := by decide +kernel
      have he675 : (1 : Int) ≠ 0 := by decide +kernel
      have he676 : (1 : Int) ≠ 0 := by decide +kernel
      have he677 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he678 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he674 he675 he676 he677
      have he679 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)).hi = N3.frac (0) 1 := he673.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he659).trans he678)
      have he680 : (1 : Int) ≠ 0 := by decide +kernel
      have he681 : (1 : Int) ≠ 0 := by decide +kernel
      have he682 : (1 : Int) ≠ 0 := by decide +kernel
      have he683 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he684 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he680 he681 he682 he683
      have he685 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he651 he672).trans he684
      have he686 : (1 : Int) ≠ 0 := by decide +kernel
      have he687 : (1 : Int) ≠ 0 := by decide +kernel
      have he688 : (1 : Int) ≠ 0 := by decide +kernel
      have he689 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he690 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he686 he687 he688 he689
      have he691 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he658 he679).trans he690
      have he692 : (q11EdgeEndpointPi082F01.l).lo = N3.frac (329805586269) 1099511627776 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he693 : (q11EdgeEndpointPi082F01.l).hi = N3.frac (164902793135) 549755813888 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he694 : (0 : Int) < 1 := by decide +kernel
      have he695 : (0 : Int) < 1 := by decide +kernel
      have he696 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he697 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he695 he694 he696)
      have he698 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F01.l).lo) := by simp only [QI.smul, if_pos he697]
      have he699 : (1 : Int) ≠ 0 := by decide +kernel
      have he700 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he701 : (1 : Int) ≠ 0 := by decide +kernel
      have he702 : (0 : Int) * (329805586269) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he703 : N3.frac (0) 1 * N3.frac (329805586269) 1099511627776 = N3.frac (0) 1 := N3.mul he699 he700 he701 he702
      have he704 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)).lo = N3.frac (0) 1 := he698.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he692).trans he703)
      have he705 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F01.l).hi) := by simp only [QI.smul, if_pos he697]
      have he706 : (1 : Int) ≠ 0 := by decide +kernel
      have he707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he708 : (1 : Int) ≠ 0 := by decide +kernel
      have he709 : (0 : Int) * (164902793135) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he710 : N3.frac (0) 1 * N3.frac (164902793135) 549755813888 = N3.frac (0) 1 := N3.mul he706 he707 he708 he709
      have he711 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)).hi = N3.frac (0) 1 := he705.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he693).trans he710)
      have he712 : (q11EdgeEndpointPi082F01.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he713 : (q11EdgeEndpointPi082F01.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he714 : (0 : Int) < 200 := by decide +kernel
      have he715 : (0 : Int) < 1 := by decide +kernel
      have he716 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he717 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he714 he715 he716)
      have he718 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he717
      have he719 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F01.a).hi) := by simp only [QI.smul, if_neg he718]
      have he720 : (200 : Int) ≠ 0 := by decide +kernel
      have he721 : (1 : Int) ≠ 0 := by decide +kernel
      have he722 : (1 : Int) ≠ 0 := by decide +kernel
      have he723 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he724 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he720 he721 he722 he723
      have he725 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)).lo = N3.frac (0) 1 := he719.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he713).trans he724)
      have he726 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F01.a).lo) := by simp only [QI.smul, if_neg he718]
      have he727 : (200 : Int) ≠ 0 := by decide +kernel
      have he728 : (1 : Int) ≠ 0 := by decide +kernel
      have he729 : (1 : Int) ≠ 0 := by decide +kernel
      have he730 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he731 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he727 he728 he729 he730
      have he732 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)).hi = N3.frac (0) 1 := he726.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he712).trans he731)
      have he733 : (1 : Int) ≠ 0 := by decide +kernel
      have he734 : (1 : Int) ≠ 0 := by decide +kernel
      have he735 : (1 : Int) ≠ 0 := by decide +kernel
      have he736 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he737 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he733 he734 he735 he736
      have he738 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he704 he725).trans he737
      have he739 : (1 : Int) ≠ 0 := by decide +kernel
      have he740 : (1 : Int) ≠ 0 := by decide +kernel
      have he741 : (1 : Int) ≠ 0 := by decide +kernel
      have he742 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he743 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he739 he740 he741 he742
      have he744 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he711 he732).trans he743
      have he745 : (q11EdgeEndpointPi082F02.l).lo = N3.frac (1878692017081) 2199023255552 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he746 : (q11EdgeEndpointPi082F02.l).hi = N3.frac (1878692018283) 2199023255552 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he747 : (0 : Int) < 1 := by decide +kernel
      have he748 : (0 : Int) < 1 := by decide +kernel
      have he749 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he750 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he748 he747 he749)
      have he751 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F02.l).lo) := by simp only [QI.smul, if_pos he750]
      have he752 : (1 : Int) ≠ 0 := by decide +kernel
      have he753 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he754 : (1 : Int) ≠ 0 := by decide +kernel
      have he755 : (0 : Int) * (1878692017081) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he756 : N3.frac (0) 1 * N3.frac (1878692017081) 2199023255552 = N3.frac (0) 1 := N3.mul he752 he753 he754 he755
      have he757 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)).lo = N3.frac (0) 1 := he751.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he745).trans he756)
      have he758 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F02.l).hi) := by simp only [QI.smul, if_pos he750]
      have he759 : (1 : Int) ≠ 0 := by decide +kernel
      have he760 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he761 : (1 : Int) ≠ 0 := by decide +kernel
      have he762 : (0 : Int) * (1878692018283) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he763 : N3.frac (0) 1 * N3.frac (1878692018283) 2199023255552 = N3.frac (0) 1 := N3.mul he759 he760 he761 he762
      have he764 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)).hi = N3.frac (0) 1 := he758.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he746).trans he763)
      have he765 : (q11EdgeEndpointPi082F02.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he766 : (q11EdgeEndpointPi082F02.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he767 : (0 : Int) < 200 := by decide +kernel
      have he768 : (0 : Int) < 1 := by decide +kernel
      have he769 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he770 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he767 he768 he769)
      have he771 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he770
      have he772 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F02.a).hi) := by simp only [QI.smul, if_neg he771]
      have he773 : (200 : Int) ≠ 0 := by decide +kernel
      have he774 : (1 : Int) ≠ 0 := by decide +kernel
      have he775 : (1 : Int) ≠ 0 := by decide +kernel
      have he776 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he777 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he773 he774 he775 he776
      have he778 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)).lo = N3.frac (0) 1 := he772.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he766).trans he777)
      have he779 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F02.a).lo) := by simp only [QI.smul, if_neg he771]
      have he780 : (200 : Int) ≠ 0 := by decide +kernel
      have he781 : (1 : Int) ≠ 0 := by decide +kernel
      have he782 : (1 : Int) ≠ 0 := by decide +kernel
      have he783 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he784 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he780 he781 he782 he783
      have he785 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)).hi = N3.frac (0) 1 := he779.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he765).trans he784)
      have he786 : (1 : Int) ≠ 0 := by decide +kernel
      have he787 : (1 : Int) ≠ 0 := by decide +kernel
      have he788 : (1 : Int) ≠ 0 := by decide +kernel
      have he789 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he790 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he786 he787 he788 he789
      have he791 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he757 he778).trans he790
      have he792 : (1 : Int) ≠ 0 := by decide +kernel
      have he793 : (1 : Int) ≠ 0 := by decide +kernel
      have he794 : (1 : Int) ≠ 0 := by decide +kernel
      have he795 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he796 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he792 he793 he794 he795
      have he797 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he764 he785).trans he796
      have he798 : (q11EdgeEndpointPi082F03.l).lo = N3.frac (2658400626329) 2199023255552 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he799 : (q11EdgeEndpointPi082F03.l).hi = N3.frac (2658400627015) 2199023255552 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he800 : (0 : Int) < 1 := by decide +kernel
      have he801 : (0 : Int) < 1 := by decide +kernel
      have he802 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he803 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he801 he800 he802)
      have he804 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F03.l).lo) := by simp only [QI.smul, if_pos he803]
      have he805 : (1 : Int) ≠ 0 := by decide +kernel
      have he806 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he807 : (1 : Int) ≠ 0 := by decide +kernel
      have he808 : (0 : Int) * (2658400626329) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he809 : N3.frac (0) 1 * N3.frac (2658400626329) 2199023255552 = N3.frac (0) 1 := N3.mul he805 he806 he807 he808
      have he810 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)).lo = N3.frac (0) 1 := he804.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he798).trans he809)
      have he811 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F03.l).hi) := by simp only [QI.smul, if_pos he803]
      have he812 : (1 : Int) ≠ 0 := by decide +kernel
      have he813 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he814 : (1 : Int) ≠ 0 := by decide +kernel
      have he815 : (0 : Int) * (2658400627015) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he816 : N3.frac (0) 1 * N3.frac (2658400627015) 2199023255552 = N3.frac (0) 1 := N3.mul he812 he813 he814 he815
      have he817 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)).hi = N3.frac (0) 1 := he811.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he799).trans he816)
      have he818 : (q11EdgeEndpointPi082F03.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he819 : (q11EdgeEndpointPi082F03.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he820 : (0 : Int) < 200 := by decide +kernel
      have he821 : (0 : Int) < 1 := by decide +kernel
      have he822 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he823 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he820 he821 he822)
      have he824 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he823
      have he825 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F03.a).hi) := by simp only [QI.smul, if_neg he824]
      have he826 : (200 : Int) ≠ 0 := by decide +kernel
      have he827 : (1 : Int) ≠ 0 := by decide +kernel
      have he828 : (1 : Int) ≠ 0 := by decide +kernel
      have he829 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he830 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he826 he827 he828 he829
      have he831 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)).lo = N3.frac (0) 1 := he825.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he819).trans he830)
      have he832 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F03.a).lo) := by simp only [QI.smul, if_neg he824]
      have he833 : (200 : Int) ≠ 0 := by decide +kernel
      have he834 : (1 : Int) ≠ 0 := by decide +kernel
      have he835 : (1 : Int) ≠ 0 := by decide +kernel
      have he836 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he837 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he833 he834 he835 he836
      have he838 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)).hi = N3.frac (0) 1 := he832.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he818).trans he837)
      have he839 : (1 : Int) ≠ 0 := by decide +kernel
      have he840 : (1 : Int) ≠ 0 := by decide +kernel
      have he841 : (1 : Int) ≠ 0 := by decide +kernel
      have he842 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he843 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he839 he840 he841 he842
      have he844 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he810 he831).trans he843
      have he845 : (1 : Int) ≠ 0 := by decide +kernel
      have he846 : (1 : Int) ≠ 0 := by decide +kernel
      have he847 : (1 : Int) ≠ 0 := by decide +kernel
      have he848 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he849 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he845 he846 he847 he848
      have he850 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he817 he838).trans he849
      have he851 : (q11EdgeEndpointPi082F04.l).lo = N3.frac (3232849766285) 2199023255552 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he852 : (q11EdgeEndpointPi082F04.l).hi = N3.frac (1616424883143) 1099511627776 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he853 : (0 : Int) < 1 := by decide +kernel
      have he854 : (0 : Int) < 1 := by decide +kernel
      have he855 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he856 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he854 he853 he855)
      have he857 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F04.l).lo) := by simp only [QI.smul, if_pos he856]
      have he858 : (1 : Int) ≠ 0 := by decide +kernel
      have he859 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he860 : (1 : Int) ≠ 0 := by decide +kernel
      have he861 : (0 : Int) * (3232849766285) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he862 : N3.frac (0) 1 * N3.frac (3232849766285) 2199023255552 = N3.frac (0) 1 := N3.mul he858 he859 he860 he861
      have he863 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)).lo = N3.frac (0) 1 := he857.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he851).trans he862)
      have he864 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082F04.l).hi) := by simp only [QI.smul, if_pos he856]
      have he865 : (1 : Int) ≠ 0 := by decide +kernel
      have he866 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he867 : (1 : Int) ≠ 0 := by decide +kernel
      have he868 : (0 : Int) * (1616424883143) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he869 : N3.frac (0) 1 * N3.frac (1616424883143) 1099511627776 = N3.frac (0) 1 := N3.mul he865 he866 he867 he868
      have he870 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)).hi = N3.frac (0) 1 := he864.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he852).trans he869)
      have he871 : (q11EdgeEndpointPi082F04.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he872 : (q11EdgeEndpointPi082F04.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he873 : (0 : Int) < 200 := by decide +kernel
      have he874 : (0 : Int) < 1 := by decide +kernel
      have he875 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he876 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he873 he874 he875)
      have he877 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he876
      have he878 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F04.a).hi) := by simp only [QI.smul, if_neg he877]
      have he879 : (200 : Int) ≠ 0 := by decide +kernel
      have he880 : (1 : Int) ≠ 0 := by decide +kernel
      have he881 : (1 : Int) ≠ 0 := by decide +kernel
      have he882 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he883 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he879 he880 he881 he882
      have he884 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a)).lo = N3.frac (0) 1 := he878.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he872).trans he883)
      have he885 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082F04.a).lo) := by simp only [QI.smul, if_neg he877]
      have he886 : (200 : Int) ≠ 0 := by decide +kernel
      have he887 : (1 : Int) ≠ 0 := by decide +kernel
      have he888 : (1 : Int) ≠ 0 := by decide +kernel
      have he889 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he890 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he886 he887 he888 he889
      have he891 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a)).hi = N3.frac (0) 1 := he885.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he871).trans he890)
      have he892 : (1 : Int) ≠ 0 := by decide +kernel
      have he893 : (1 : Int) ≠ 0 := by decide +kernel
      have he894 : (1 : Int) ≠ 0 := by decide +kernel
      have he895 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he896 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he892 he893 he894 he895
      have he897 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he863 he884).trans he896
      have he898 : (1 : Int) ≠ 0 := by decide +kernel
      have he899 : (1 : Int) ≠ 0 := by decide +kernel
      have he900 : (1 : Int) ≠ 0 := by decide +kernel
      have he901 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he902 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he898 he899 he900 he901
      have he903 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he870 he891).trans he902
      have he904 : (q11EdgeEndpointPi082E0.l).lo = N3.frac (-1042220221847) 549755813888 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he905 : (q11EdgeEndpointPi082E0.l).hi = N3.frac (-4168880887157) 2199023255552 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he906 : (0 : Int) < 1 := by decide +kernel
      have he907 : (0 : Int) < 1 := by decide +kernel
      have he908 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he909 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he907 he906 he908)
      have he910 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082E0.l).lo) := by simp only [QI.smul, if_pos he909]
      have he911 : (1 : Int) ≠ 0 := by decide +kernel
      have he912 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he913 : (1 : Int) ≠ 0 := by decide +kernel
      have he914 : (0 : Int) * (-1042220221847) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he915 : N3.frac (0) 1 * N3.frac (-1042220221847) 549755813888 = N3.frac (0) 1 := N3.mul he911 he912 he913 he914
      have he916 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)).lo = N3.frac (0) 1 := he910.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he904).trans he915)
      have he917 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082E0.l).hi) := by simp only [QI.smul, if_pos he909]
      have he918 : (1 : Int) ≠ 0 := by decide +kernel
      have he919 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he920 : (1 : Int) ≠ 0 := by decide +kernel
      have he921 : (0 : Int) * (-4168880887157) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he922 : N3.frac (0) 1 * N3.frac (-4168880887157) 2199023255552 = N3.frac (0) 1 := N3.mul he918 he919 he920 he921
      have he923 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)).hi = N3.frac (0) 1 := he917.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he905).trans he922)
      have he924 : (q11EdgeEndpointPi082E0.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he925 : (q11EdgeEndpointPi082E0.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he926 : (0 : Int) < 200 := by decide +kernel
      have he927 : (0 : Int) < 1 := by decide +kernel
      have he928 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he929 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he926 he927 he928)
      have he930 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he929
      have he931 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082E0.a).hi) := by simp only [QI.smul, if_neg he930]
      have he932 : (200 : Int) ≠ 0 := by decide +kernel
      have he933 : (1 : Int) ≠ 0 := by decide +kernel
      have he934 : (1 : Int) ≠ 0 := by decide +kernel
      have he935 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he936 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he932 he933 he934 he935
      have he937 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)).lo = N3.frac (0) 1 := he931.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he925).trans he936)
      have he938 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082E0.a).lo) := by simp only [QI.smul, if_neg he930]
      have he939 : (200 : Int) ≠ 0 := by decide +kernel
      have he940 : (1 : Int) ≠ 0 := by decide +kernel
      have he941 : (1 : Int) ≠ 0 := by decide +kernel
      have he942 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he943 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he939 he940 he941 he942
      have he944 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)).hi = N3.frac (0) 1 := he938.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he924).trans he943)
      have he945 : (1 : Int) ≠ 0 := by decide +kernel
      have he946 : (1 : Int) ≠ 0 := by decide +kernel
      have he947 : (1 : Int) ≠ 0 := by decide +kernel
      have he948 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he949 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he945 he946 he947 he948
      have he950 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he916 he937).trans he949
      have he951 : (1 : Int) ≠ 0 := by decide +kernel
      have he952 : (1 : Int) ≠ 0 := by decide +kernel
      have he953 : (1 : Int) ≠ 0 := by decide +kernel
      have he954 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he955 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he951 he952 he953 he954
      have he956 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he923 he944).trans he955
      have he957 : (q11EdgeEndpointPi082E2.l).lo = N3.frac (841743068515) 1099511627776 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he958 : (q11EdgeEndpointPi082E2.l).hi = N3.frac (210435767129) 274877906944 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he959 : (0 : Int) < 1 := by decide +kernel
      have he960 : (0 : Int) < 1 := by decide +kernel
      have he961 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he962 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he960 he959 he961)
      have he963 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082E2.l).lo) := by simp only [QI.smul, if_pos he962]
      have he964 : (1 : Int) ≠ 0 := by decide +kernel
      have he965 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he966 : (1 : Int) ≠ 0 := by decide +kernel
      have he967 : (0 : Int) * (841743068515) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he968 : N3.frac (0) 1 * N3.frac (841743068515) 1099511627776 = N3.frac (0) 1 := N3.mul he964 he965 he966 he967
      have he969 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)).lo = N3.frac (0) 1 := he963.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he957).trans he968)
      have he970 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeEndpointPi082E2.l).hi) := by simp only [QI.smul, if_pos he962]
      have he971 : (1 : Int) ≠ 0 := by decide +kernel
      have he972 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he973 : (1 : Int) ≠ 0 := by decide +kernel
      have he974 : (0 : Int) * (210435767129) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he975 : N3.frac (0) 1 * N3.frac (210435767129) 274877906944 = N3.frac (0) 1 := N3.mul he971 he972 he973 he974
      have he976 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)).hi = N3.frac (0) 1 := he970.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he958).trans he975)
      have he977 : (q11EdgeEndpointPi082E2.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he978 : (q11EdgeEndpointPi082E2.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he979 : (0 : Int) < 200 := by decide +kernel
      have he980 : (0 : Int) < 1 := by decide +kernel
      have he981 : (-229 : Int) * 1 < (0 : Int) * 200 := by decide +kernel
      have he982 : q11EdgeEndpointPi082Yp < (0 : Rat) := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.lt he979 he980 he981)
      have he983 : ¬ (0 : Rat) ≤ q11EdgeEndpointPi082Yp := not_le_of_gt he982
      have he984 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)).lo = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082E2.a).hi) := by simp only [QI.smul, if_neg he983]
      have he985 : (200 : Int) ≠ 0 := by decide +kernel
      have he986 : (1 : Int) ≠ 0 := by decide +kernel
      have he987 : (1 : Int) ≠ 0 := by decide +kernel
      have he988 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he989 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he985 he986 he987 he988
      have he990 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)).lo = N3.frac (0) 1 := he984.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he978).trans he989)
      have he991 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)).hi = (q11EdgeEndpointPi082Yp) * ((q11EdgeEndpointPi082E2.a).lo) := by simp only [QI.smul, if_neg he983]
      have he992 : (200 : Int) ≠ 0 := by decide +kernel
      have he993 : (1 : Int) ≠ 0 := by decide +kernel
      have he994 : (1 : Int) ≠ 0 := by decide +kernel
      have he995 : (-229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he996 : N3.frac (-229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he992 he993 he994 he995
      have he997 : (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)).hi = N3.frac (0) 1 := he991.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he977).trans he996)
      have he998 : (1 : Int) ≠ 0 := by decide +kernel
      have he999 : (1 : Int) ≠ 0 := by decide +kernel
      have he1000 : (1 : Int) ≠ 0 := by decide +kernel
      have he1001 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1002 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he998 he999 he1000 he1001
      have he1003 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he969 he990).trans he1002
      have he1004 : (1 : Int) ≠ 0 := by decide +kernel
      have he1005 : (1 : Int) ≠ 0 := by decide +kernel
      have he1006 : (1 : Int) ≠ 0 := by decide +kernel
      have he1007 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1008 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1004 he1005 he1006 he1007
      have he1009 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he976 he997).trans he1008
      have he1010 : (0 : Int) < 1 := by decide +kernel
      have he1011 : (0 : Int) < 1 := by decide +kernel
      have he1012 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he1013 : (0 : Rat) ≤ q11EdgeEndpointPi082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1011 he1010 he1012)
      have he1014 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)).lo = (q11EdgeEndpointPi082Xp) * ((q11EdgeGlobals082L11).lo) := by simp only [QI.smul, if_pos he1013]
      have he1015 : (1 : Int) ≠ 0 := by decide +kernel
      have he1016 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he1017 : (1 : Int) ≠ 0 := by decide +kernel
      have he1018 : (0 : Int) * (1257187716482548928405104471) * 1 = (0 : Int) * 1 * (524288000000000000000000000) := by decide +kernel
      have he1019 : N3.frac (0) 1 * N3.frac (1257187716482548928405104471) 524288000000000000000000000 = N3.frac (0) 1 := N3.mul he1015 he1016 he1017 he1018
      have he1020 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)).lo = N3.frac (0) 1 := he1014.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he151).trans he1019)
      have he1021 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)).hi = (q11EdgeEndpointPi082Xp) * ((q11EdgeGlobals082L11).hi) := by simp only [QI.smul, if_pos he1013]
      have he1022 : (1 : Int) ≠ 0 := by decide +kernel
      have he1023 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he1024 : (1 : Int) ≠ 0 := by decide +kernel
      have he1025 : (0 : Int) * (157148464642155793327314923) * 1 = (0 : Int) * 1 * (65536000000000000000000000) := by decide +kernel
      have he1026 : N3.frac (0) 1 * N3.frac (157148464642155793327314923) 65536000000000000000000000 = N3.frac (0) 1 := N3.mul he1022 he1023 he1024 he1025
      have he1027 : (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)).hi = N3.frac (0) 1 := he1021.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he152).trans he1026)
      have he1028 : (1 : Int) ≠ 0 := by decide +kernel
      have he1029 : (1 : Int) ≠ 0 := by decide +kernel
      have he1030 : (1 : Int) ≠ 0 := by decide +kernel
      have he1031 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1032 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1028 he1029 he1030 he1031
      have he1033 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he208 he267).trans he1032
      have he1034 : (1 : Int) ≠ 0 := by decide +kernel
      have he1035 : (1 : Int) ≠ 0 := by decide +kernel
      have he1036 : (1 : Int) ≠ 0 := by decide +kernel
      have he1037 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1038 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1034 he1035 he1036 he1037
      have he1039 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he214 he261).trans he1038
      have he1040 : (0 : Int) < 93750000000 := by decide +kernel
      have he1041 : (0 : Int) < 1 := by decide +kernel
      have he1042 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
      have he1043 : (0 : Rat) ≤ q11RhoPQ 0 := by rw [he19] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1041 he1040 he1042)
      have he1044 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))))).lo = (q11RhoPQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))).lo) := by simp only [QI.smul, if_pos he1043]
      have he1045 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1046 : (1 : Int) ≠ 0 := by decide +kernel
      have he1047 : (1 : Int) ≠ 0 := by decide +kernel
      have he1048 : (7 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1049 : N3.frac (7) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1045 he1046 he1047 he1048
      have he1050 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))))).lo = N3.frac (0) 1 := he1044.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he1033).trans he1049)
      have he1051 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))))).hi = (q11RhoPQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))).hi) := by simp only [QI.smul, if_pos he1043]
      have he1052 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1053 : (1 : Int) ≠ 0 := by decide +kernel
      have he1054 : (1 : Int) ≠ 0 := by decide +kernel
      have he1055 : (7 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1056 : N3.frac (7) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1052 he1053 he1054 he1055
      have he1057 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))))).hi = N3.frac (0) 1 := he1051.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he1039).trans he1056)
      have he1058 : (1 : Int) ≠ 0 := by decide +kernel
      have he1059 : (1 : Int) ≠ 0 := by decide +kernel
      have he1060 : (1 : Int) ≠ 0 := by decide +kernel
      have he1061 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1062 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1058 he1059 he1060 he1061
      have he1063 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he2 he1050).trans he1062
      have he1064 : (1 : Int) ≠ 0 := by decide +kernel
      have he1065 : (1 : Int) ≠ 0 := by decide +kernel
      have he1066 : (1 : Int) ≠ 0 := by decide +kernel
      have he1067 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1068 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1064 he1065 he1066 he1067
      have he1069 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he3 he1057).trans he1068
      have he1070 : (1 : Int) ≠ 0 := by decide +kernel
      have he1071 : (1 : Int) ≠ 0 := by decide +kernel
      have he1072 : (1 : Int) ≠ 0 := by decide +kernel
      have he1073 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1074 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1070 he1071 he1072 he1073
      have he1075 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he261 he320).trans he1074
      have he1076 : (1 : Int) ≠ 0 := by decide +kernel
      have he1077 : (1 : Int) ≠ 0 := by decide +kernel
      have he1078 : (1 : Int) ≠ 0 := by decide +kernel
      have he1079 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1080 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1076 he1077 he1078 he1079
      have he1081 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he267 he314).trans he1080
      have he1082 : (0 : Int) < 1 := by decide +kernel
      have he1083 : (0 : Int) < 1 := by decide +kernel
      have he1084 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he1085 : (0 : Rat) ≤ q11RhoPQ 1 := by rw [he32] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1083 he1082 he1084)
      have he1086 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))))).lo = (q11RhoPQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))).lo) := by simp only [QI.smul, if_pos he1085]
      have he1087 : (1 : Int) ≠ 0 := by decide +kernel
      have he1088 : (1 : Int) ≠ 0 := by decide +kernel
      have he1089 : (1 : Int) ≠ 0 := by decide +kernel
      have he1090 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1091 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1087 he1088 he1089 he1090
      have he1092 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))))).lo = N3.frac (0) 1 := he1086.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he1075).trans he1091)
      have he1093 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))))).hi = (q11RhoPQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))).hi) := by simp only [QI.smul, if_pos he1085]
      have he1094 : (1 : Int) ≠ 0 := by decide +kernel
      have he1095 : (1 : Int) ≠ 0 := by decide +kernel
      have he1096 : (1 : Int) ≠ 0 := by decide +kernel
      have he1097 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1098 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1094 he1095 he1096 he1097
      have he1099 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))))).hi = N3.frac (0) 1 := he1093.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he1081).trans he1098)
      have he1100 : (1 : Int) ≠ 0 := by decide +kernel
      have he1101 : (1 : Int) ≠ 0 := by decide +kernel
      have he1102 : (1 : Int) ≠ 0 := by decide +kernel
      have he1103 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1104 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1100 he1101 he1102 he1103
      have he1105 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1063 he1092).trans he1104
      have he1106 : (1 : Int) ≠ 0 := by decide +kernel
      have he1107 : (1 : Int) ≠ 0 := by decide +kernel
      have he1108 : (1 : Int) ≠ 0 := by decide +kernel
      have he1109 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1110 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1106 he1107 he1108 he1109
      have he1111 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1069 he1099).trans he1110
      have he1112 : (1 : Int) ≠ 0 := by decide +kernel
      have he1113 : (1 : Int) ≠ 0 := by decide +kernel
      have he1114 : (1 : Int) ≠ 0 := by decide +kernel
      have he1115 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1116 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1112 he1113 he1114 he1115
      have he1117 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he314 he373).trans he1116
      have he1118 : (1 : Int) ≠ 0 := by decide +kernel
      have he1119 : (1 : Int) ≠ 0 := by decide +kernel
      have he1120 : (1 : Int) ≠ 0 := by decide +kernel
      have he1121 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1122 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1118 he1119 he1120 he1121
      have he1123 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he320 he367).trans he1122
      have he1124 : (0 : Int) < 15000000000 := by decide +kernel
      have he1125 : (0 : Int) < 1 := by decide +kernel
      have he1126 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
      have he1127 : (0 : Rat) ≤ q11RhoPQ 2 := by rw [he45] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1125 he1124 he1126)
      have he1128 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))))).lo = (q11RhoPQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))).lo) := by simp only [QI.smul, if_pos he1127]
      have he1129 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he1130 : (1 : Int) ≠ 0 := by decide +kernel
      have he1131 : (1 : Int) ≠ 0 := by decide +kernel
      have he1132 : (4308106253 : Int) * (0) * 1 = (0 : Int) * 15000000000 * (1) := by decide +kernel
      have he1133 : N3.frac (4308106253) 15000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1129 he1130 he1131 he1132
      have he1134 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))))).lo = N3.frac (0) 1 := he1128.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he1117).trans he1133)
      have he1135 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))))).hi = (q11RhoPQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))).hi) := by simp only [QI.smul, if_pos he1127]
      have he1136 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he1137 : (1 : Int) ≠ 0 := by decide +kernel
      have he1138 : (1 : Int) ≠ 0 := by decide +kernel
      have he1139 : (4308106253 : Int) * (0) * 1 = (0 : Int) * 15000000000 * (1) := by decide +kernel
      have he1140 : N3.frac (4308106253) 15000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1136 he1137 he1138 he1139
      have he1141 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))))).hi = N3.frac (0) 1 := he1135.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he1123).trans he1140)
      have he1142 : (1 : Int) ≠ 0 := by decide +kernel
      have he1143 : (1 : Int) ≠ 0 := by decide +kernel
      have he1144 : (1 : Int) ≠ 0 := by decide +kernel
      have he1145 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1146 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1142 he1143 he1144 he1145
      have he1147 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1105 he1134).trans he1146
      have he1148 : (1 : Int) ≠ 0 := by decide +kernel
      have he1149 : (1 : Int) ≠ 0 := by decide +kernel
      have he1150 : (1 : Int) ≠ 0 := by decide +kernel
      have he1151 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1152 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1148 he1149 he1150 he1151
      have he1153 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1111 he1141).trans he1152
      have he1154 : (1 : Int) ≠ 0 := by decide +kernel
      have he1155 : (1 : Int) ≠ 0 := by decide +kernel
      have he1156 : (1 : Int) ≠ 0 := by decide +kernel
      have he1157 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1158 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1154 he1155 he1156 he1157
      have he1159 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he367 he426).trans he1158
      have he1160 : (1 : Int) ≠ 0 := by decide +kernel
      have he1161 : (1 : Int) ≠ 0 := by decide +kernel
      have he1162 : (1 : Int) ≠ 0 := by decide +kernel
      have he1163 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1164 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1160 he1161 he1162 he1163
      have he1165 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he373 he420).trans he1164
      have he1166 : (0 : Int) < 375000000000 := by decide +kernel
      have he1167 : (0 : Int) < 1 := by decide +kernel
      have he1168 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
      have he1169 : (0 : Rat) ≤ q11RhoPQ 3 := by rw [he54] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1167 he1166 he1168)
      have he1170 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))))).lo = (q11RhoPQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))).lo) := by simp only [QI.smul, if_pos he1169]
      have he1171 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he1172 : (1 : Int) ≠ 0 := by decide +kernel
      have he1173 : (1 : Int) ≠ 0 := by decide +kernel
      have he1174 : (206939134529 : Int) * (0) * 1 = (0 : Int) * 375000000000 * (1) := by decide +kernel
      have he1175 : N3.frac (206939134529) 375000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1171 he1172 he1173 he1174
      have he1176 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))))).lo = N3.frac (0) 1 := he1170.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he1159).trans he1175)
      have he1177 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))))).hi = (q11RhoPQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))).hi) := by simp only [QI.smul, if_pos he1169]
      have he1178 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he1179 : (1 : Int) ≠ 0 := by decide +kernel
      have he1180 : (1 : Int) ≠ 0 := by decide +kernel
      have he1181 : (206939134529 : Int) * (0) * 1 = (0 : Int) * 375000000000 * (1) := by decide +kernel
      have he1182 : N3.frac (206939134529) 375000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1178 he1179 he1180 he1181
      have he1183 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))))).hi = N3.frac (0) 1 := he1177.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he1165).trans he1182)
      have he1184 : (1 : Int) ≠ 0 := by decide +kernel
      have he1185 : (1 : Int) ≠ 0 := by decide +kernel
      have he1186 : (1 : Int) ≠ 0 := by decide +kernel
      have he1187 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1188 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1184 he1185 he1186 he1187
      have he1189 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1147 he1176).trans he1188
      have he1190 : (1 : Int) ≠ 0 := by decide +kernel
      have he1191 : (1 : Int) ≠ 0 := by decide +kernel
      have he1192 : (1 : Int) ≠ 0 := by decide +kernel
      have he1193 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1194 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1190 he1191 he1192 he1193
      have he1195 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1153 he1183).trans he1194
      have he1196 : (1 : Int) ≠ 0 := by decide +kernel
      have he1197 : (1 : Int) ≠ 0 := by decide +kernel
      have he1198 : (1 : Int) ≠ 0 := by decide +kernel
      have he1199 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1200 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1196 he1197 he1198 he1199
      have he1201 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he420 he479).trans he1200
      have he1202 : (1 : Int) ≠ 0 := by decide +kernel
      have he1203 : (1 : Int) ≠ 0 := by decide +kernel
      have he1204 : (1 : Int) ≠ 0 := by decide +kernel
      have he1205 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1206 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1202 he1203 he1204 he1205
      have he1207 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he426 he473).trans he1206
      have he1208 : (0 : Int) < 7500000000 := by decide +kernel
      have he1209 : (0 : Int) < 1 := by decide +kernel
      have he1210 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
      have he1211 : (0 : Rat) ≤ q11RhoPQ 4 := by rw [he67] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1209 he1208 he1210)
      have he1212 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))))).lo = (q11RhoPQ 4) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))).lo) := by simp only [QI.smul, if_pos he1211]
      have he1213 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he1214 : (1 : Int) ≠ 0 := by decide +kernel
      have he1215 : (1 : Int) ≠ 0 := by decide +kernel
      have he1216 : (5217083837 : Int) * (0) * 1 = (0 : Int) * 7500000000 * (1) := by decide +kernel
      have he1217 : N3.frac (5217083837) 7500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1213 he1214 he1215 he1216
      have he1218 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))))).lo = N3.frac (0) 1 := he1212.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he1201).trans he1217)
      have he1219 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))))).hi = (q11RhoPQ 4) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))).hi) := by simp only [QI.smul, if_pos he1211]
      have he1220 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he1221 : (1 : Int) ≠ 0 := by decide +kernel
      have he1222 : (1 : Int) ≠ 0 := by decide +kernel
      have he1223 : (5217083837 : Int) * (0) * 1 = (0 : Int) * 7500000000 * (1) := by decide +kernel
      have he1224 : N3.frac (5217083837) 7500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1220 he1221 he1222 he1223
      have he1225 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))))).hi = N3.frac (0) 1 := he1219.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he1207).trans he1224)
      have he1226 : (1 : Int) ≠ 0 := by decide +kernel
      have he1227 : (1 : Int) ≠ 0 := by decide +kernel
      have he1228 : (1 : Int) ≠ 0 := by decide +kernel
      have he1229 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1230 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1226 he1227 he1228 he1229
      have he1231 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1189 he1218).trans he1230
      have he1232 : (1 : Int) ≠ 0 := by decide +kernel
      have he1233 : (1 : Int) ≠ 0 := by decide +kernel
      have he1234 : (1 : Int) ≠ 0 := by decide +kernel
      have he1235 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1236 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1232 he1233 he1234 he1235
      have he1237 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1195 he1225).trans he1236
      have he1238 : (1 : Int) ≠ 0 := by decide +kernel
      have he1239 : (1 : Int) ≠ 0 := by decide +kernel
      have he1240 : (1 : Int) ≠ 0 := by decide +kernel
      have he1241 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1242 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1238 he1239 he1240 he1241
      have he1243 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he473 he532).trans he1242
      have he1244 : (1 : Int) ≠ 0 := by decide +kernel
      have he1245 : (1 : Int) ≠ 0 := by decide +kernel
      have he1246 : (1 : Int) ≠ 0 := by decide +kernel
      have he1247 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1248 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1244 he1245 he1246 he1247
      have he1249 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he479 he526).trans he1248
      have he1250 : (0 : Int) < 93750000000 := by decide +kernel
      have he1251 : (0 : Int) < 1 := by decide +kernel
      have he1252 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
      have he1253 : (0 : Rat) ≤ q11RhoPQ 5 := by rw [he80] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1251 he1250 he1252)
      have he1254 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))))).lo = (q11RhoPQ 5) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))).lo) := by simp only [QI.smul, if_pos he1253]
      have he1255 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1256 : (1 : Int) ≠ 0 := by decide +kernel
      have he1257 : (1 : Int) ≠ 0 := by decide +kernel
      have he1258 : (80414701531 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1259 : N3.frac (80414701531) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1255 he1256 he1257 he1258
      have he1260 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))))).lo = N3.frac (0) 1 := he1254.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he1243).trans he1259)
      have he1261 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))))).hi = (q11RhoPQ 5) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))).hi) := by simp only [QI.smul, if_pos he1253]
      have he1262 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1263 : (1 : Int) ≠ 0 := by decide +kernel
      have he1264 : (1 : Int) ≠ 0 := by decide +kernel
      have he1265 : (80414701531 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1266 : N3.frac (80414701531) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1262 he1263 he1264 he1265
      have he1267 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))))).hi = N3.frac (0) 1 := he1261.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he1249).trans he1266)
      have he1268 : (1 : Int) ≠ 0 := by decide +kernel
      have he1269 : (1 : Int) ≠ 0 := by decide +kernel
      have he1270 : (1 : Int) ≠ 0 := by decide +kernel
      have he1271 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1272 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1268 he1269 he1270 he1271
      have he1273 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1231 he1260).trans he1272
      have he1274 : (1 : Int) ≠ 0 := by decide +kernel
      have he1275 : (1 : Int) ≠ 0 := by decide +kernel
      have he1276 : (1 : Int) ≠ 0 := by decide +kernel
      have he1277 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1278 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1274 he1275 he1276 he1277
      have he1279 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1237 he1267).trans he1278
      have he1280 : (1 : Int) ≠ 0 := by decide +kernel
      have he1281 : (1 : Int) ≠ 0 := by decide +kernel
      have he1282 : (1 : Int) ≠ 0 := by decide +kernel
      have he1283 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1284 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1280 he1281 he1282 he1283
      have he1285 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he526 he585).trans he1284
      have he1286 : (1 : Int) ≠ 0 := by decide +kernel
      have he1287 : (1 : Int) ≠ 0 := by decide +kernel
      have he1288 : (1 : Int) ≠ 0 := by decide +kernel
      have he1289 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1290 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1286 he1287 he1288 he1289
      have he1291 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he532 he579).trans he1290
      have he1292 : (0 : Int) < 93750000000 := by decide +kernel
      have he1293 : (0 : Int) < 1 := by decide +kernel
      have he1294 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he1295 : (0 : Rat) ≤ q11RhoPQ 6 := by rw [he93] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1293 he1292 he1294)
      have he1296 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))))).lo = (q11RhoPQ 6) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))).lo) := by simp only [QI.smul, if_pos he1295]
      have he1297 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1298 : (1 : Int) ≠ 0 := by decide +kernel
      have he1299 : (1 : Int) ≠ 0 := by decide +kernel
      have he1300 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1301 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1297 he1298 he1299 he1300
      have he1302 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))))).lo = N3.frac (0) 1 := he1296.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he1285).trans he1301)
      have he1303 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))))).hi = (q11RhoPQ 6) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))).hi) := by simp only [QI.smul, if_pos he1295]
      have he1304 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1305 : (1 : Int) ≠ 0 := by decide +kernel
      have he1306 : (1 : Int) ≠ 0 := by decide +kernel
      have he1307 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1308 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1304 he1305 he1306 he1307
      have he1309 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))))).hi = N3.frac (0) 1 := he1303.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he1291).trans he1308)
      have he1310 : (1 : Int) ≠ 0 := by decide +kernel
      have he1311 : (1 : Int) ≠ 0 := by decide +kernel
      have he1312 : (1 : Int) ≠ 0 := by decide +kernel
      have he1313 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1314 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1310 he1311 he1312 he1313
      have he1315 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1273 he1302).trans he1314
      have he1316 : (1 : Int) ≠ 0 := by decide +kernel
      have he1317 : (1 : Int) ≠ 0 := by decide +kernel
      have he1318 : (1 : Int) ≠ 0 := by decide +kernel
      have he1319 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1320 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1316 he1317 he1318 he1319
      have he1321 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1279 he1309).trans he1320
      have he1322 : (1 : Int) ≠ 0 := by decide +kernel
      have he1323 : (1 : Int) ≠ 0 := by decide +kernel
      have he1324 : (1 : Int) ≠ 0 := by decide +kernel
      have he1325 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1326 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1322 he1323 he1324 he1325
      have he1327 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he579 he638).trans he1326
      have he1328 : (1 : Int) ≠ 0 := by decide +kernel
      have he1329 : (1 : Int) ≠ 0 := by decide +kernel
      have he1330 : (1 : Int) ≠ 0 := by decide +kernel
      have he1331 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1332 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1328 he1329 he1330 he1331
      have he1333 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he585 he632).trans he1332
      have he1334 : (0 : Int) < 93750000000 := by decide +kernel
      have he1335 : (0 : Int) < 1 := by decide +kernel
      have he1336 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he1337 : (0 : Rat) ≤ q11RhoPQ 7 := by rw [he98] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1335 he1334 he1336)
      have he1338 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))).lo = (q11RhoPQ 7) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).lo) := by simp only [QI.smul, if_pos he1337]
      have he1339 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1340 : (1 : Int) ≠ 0 := by decide +kernel
      have he1341 : (1 : Int) ≠ 0 := by decide +kernel
      have he1342 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1343 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1339 he1340 he1341 he1342
      have he1344 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))).lo = N3.frac (0) 1 := he1338.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he1327).trans he1343)
      have he1345 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))).hi = (q11RhoPQ 7) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).hi) := by simp only [QI.smul, if_pos he1337]
      have he1346 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1347 : (1 : Int) ≠ 0 := by decide +kernel
      have he1348 : (1 : Int) ≠ 0 := by decide +kernel
      have he1349 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1350 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1346 he1347 he1348 he1349
      have he1351 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))).hi = N3.frac (0) 1 := he1345.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he1333).trans he1350)
      have he1352 : (1 : Int) ≠ 0 := by decide +kernel
      have he1353 : (1 : Int) ≠ 0 := by decide +kernel
      have he1354 : (1 : Int) ≠ 0 := by decide +kernel
      have he1355 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1356 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1352 he1353 he1354 he1355
      have he1357 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1315 he1344).trans he1356
      have he1358 : (1 : Int) ≠ 0 := by decide +kernel
      have he1359 : (1 : Int) ≠ 0 := by decide +kernel
      have he1360 : (1 : Int) ≠ 0 := by decide +kernel
      have he1361 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1362 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1358 he1359 he1360 he1361
      have he1363 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1321 he1351).trans he1362
      have he1364 : (1 : Int) ≠ 0 := by decide +kernel
      have he1365 : (1 : Int) ≠ 0 := by decide +kernel
      have he1366 : (1 : Int) ≠ 0 := by decide +kernel
      have he1367 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1368 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1364 he1365 he1366 he1367
      have he1369 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he738 he691).trans he1368
      have he1370 : (1 : Int) ≠ 0 := by decide +kernel
      have he1371 : (1 : Int) ≠ 0 := by decide +kernel
      have he1372 : (1 : Int) ≠ 0 := by decide +kernel
      have he1373 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1374 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1370 he1371 he1372 he1373
      have he1375 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he744 he685).trans he1374
      have he1376 : (0 : Int) < 187500000000 := by decide +kernel
      have he1377 : (0 : Int) < 1 := by decide +kernel
      have he1378 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
      have he1379 : (0 : Rat) ≤ q11RhoFQ 0 := by rw [he112] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1377 he1376 he1378)
      have he1380 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))))).lo = (q11RhoFQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))).lo) := by simp only [QI.smul, if_pos he1379]
      have he1381 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he1382 : (1 : Int) ≠ 0 := by decide +kernel
      have he1383 : (1 : Int) ≠ 0 := by decide +kernel
      have he1384 : (145909140791 : Int) * (0) * 1 = (0 : Int) * 187500000000 * (1) := by decide +kernel
      have he1385 : N3.frac (145909140791) 187500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1381 he1382 he1383 he1384
      have he1386 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))))).lo = N3.frac (0) 1 := he1380.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he1369).trans he1385)
      have he1387 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))))).hi = (q11RhoFQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))).hi) := by simp only [QI.smul, if_pos he1379]
      have he1388 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he1389 : (1 : Int) ≠ 0 := by decide +kernel
      have he1390 : (1 : Int) ≠ 0 := by decide +kernel
      have he1391 : (145909140791 : Int) * (0) * 1 = (0 : Int) * 187500000000 * (1) := by decide +kernel
      have he1392 : N3.frac (145909140791) 187500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1388 he1389 he1390 he1391
      have he1393 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))))).hi = N3.frac (0) 1 := he1387.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he1375).trans he1392)
      have he1394 : (1 : Int) ≠ 0 := by decide +kernel
      have he1395 : (1 : Int) ≠ 0 := by decide +kernel
      have he1396 : (1 : Int) ≠ 0 := by decide +kernel
      have he1397 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1398 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1394 he1395 he1396 he1397
      have he1399 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he2 he1386).trans he1398
      have he1400 : (1 : Int) ≠ 0 := by decide +kernel
      have he1401 : (1 : Int) ≠ 0 := by decide +kernel
      have he1402 : (1 : Int) ≠ 0 := by decide +kernel
      have he1403 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1404 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1400 he1401 he1402 he1403
      have he1405 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he3 he1393).trans he1404
      have he1406 : (1 : Int) ≠ 0 := by decide +kernel
      have he1407 : (1 : Int) ≠ 0 := by decide +kernel
      have he1408 : (1 : Int) ≠ 0 := by decide +kernel
      have he1409 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1410 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1406 he1407 he1408 he1409
      have he1411 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he791 he744).trans he1410
      have he1412 : (1 : Int) ≠ 0 := by decide +kernel
      have he1413 : (1 : Int) ≠ 0 := by decide +kernel
      have he1414 : (1 : Int) ≠ 0 := by decide +kernel
      have he1415 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1416 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1412 he1413 he1414 he1415
      have he1417 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he797 he738).trans he1416
      have he1418 : (0 : Int) < 300000000000 := by decide +kernel
      have he1419 : (0 : Int) < 1 := by decide +kernel
      have he1420 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
      have he1421 : (0 : Rat) ≤ q11RhoFQ 1 := by rw [he125] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1419 he1418 he1420)
      have he1422 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))))).lo = (q11RhoFQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))).lo) := by simp only [QI.smul, if_pos he1421]
      have he1423 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he1424 : (1 : Int) ≠ 0 := by decide +kernel
      have he1425 : (1 : Int) ≠ 0 := by decide +kernel
      have he1426 : (65207867581 : Int) * (0) * 1 = (0 : Int) * 300000000000 * (1) := by decide +kernel
      have he1427 : N3.frac (65207867581) 300000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1423 he1424 he1425 he1426
      have he1428 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))))).lo = N3.frac (0) 1 := he1422.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he1411).trans he1427)
      have he1429 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))))).hi = (q11RhoFQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))).hi) := by simp only [QI.smul, if_pos he1421]
      have he1430 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he1431 : (1 : Int) ≠ 0 := by decide +kernel
      have he1432 : (1 : Int) ≠ 0 := by decide +kernel
      have he1433 : (65207867581 : Int) * (0) * 1 = (0 : Int) * 300000000000 * (1) := by decide +kernel
      have he1434 : N3.frac (65207867581) 300000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1430 he1431 he1432 he1433
      have he1435 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))))).hi = N3.frac (0) 1 := he1429.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he1417).trans he1434)
      have he1436 : (1 : Int) ≠ 0 := by decide +kernel
      have he1437 : (1 : Int) ≠ 0 := by decide +kernel
      have he1438 : (1 : Int) ≠ 0 := by decide +kernel
      have he1439 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1440 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1436 he1437 he1438 he1439
      have he1441 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1399 he1428).trans he1440
      have he1442 : (1 : Int) ≠ 0 := by decide +kernel
      have he1443 : (1 : Int) ≠ 0 := by decide +kernel
      have he1444 : (1 : Int) ≠ 0 := by decide +kernel
      have he1445 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1446 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1442 he1443 he1444 he1445
      have he1447 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1405 he1435).trans he1446
      have he1448 : (1 : Int) ≠ 0 := by decide +kernel
      have he1449 : (1 : Int) ≠ 0 := by decide +kernel
      have he1450 : (1 : Int) ≠ 0 := by decide +kernel
      have he1451 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1452 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1448 he1449 he1450 he1451
      have he1453 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he844 he797).trans he1452
      have he1454 : (1 : Int) ≠ 0 := by decide +kernel
      have he1455 : (1 : Int) ≠ 0 := by decide +kernel
      have he1456 : (1 : Int) ≠ 0 := by decide +kernel
      have he1457 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1458 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1454 he1455 he1456 he1457
      have he1459 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he850 he791).trans he1458
      have he1460 : (0 : Int) < 500000000000 := by decide +kernel
      have he1461 : (0 : Int) < 1 := by decide +kernel
      have he1462 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
      have he1463 : (0 : Rat) ≤ q11RhoFQ 2 := by rw [he138] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1461 he1460 he1462)
      have he1464 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))))).lo = (q11RhoFQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))).lo) := by simp only [QI.smul, if_pos he1463]
      have he1465 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he1466 : (1 : Int) ≠ 0 := by decide +kernel
      have he1467 : (1 : Int) ≠ 0 := by decide +kernel
      have he1468 : (2229178589 : Int) * (0) * 1 = (0 : Int) * 500000000000 * (1) := by decide +kernel
      have he1469 : N3.frac (2229178589) 500000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1465 he1466 he1467 he1468
      have he1470 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))))).lo = N3.frac (0) 1 := he1464.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he1453).trans he1469)
      have he1471 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))))).hi = (q11RhoFQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))).hi) := by simp only [QI.smul, if_pos he1463]
      have he1472 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he1473 : (1 : Int) ≠ 0 := by decide +kernel
      have he1474 : (1 : Int) ≠ 0 := by decide +kernel
      have he1475 : (2229178589 : Int) * (0) * 1 = (0 : Int) * 500000000000 * (1) := by decide +kernel
      have he1476 : N3.frac (2229178589) 500000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1472 he1473 he1474 he1475
      have he1477 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))))).hi = N3.frac (0) 1 := he1471.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he1459).trans he1476)
      have he1478 : (1 : Int) ≠ 0 := by decide +kernel
      have he1479 : (1 : Int) ≠ 0 := by decide +kernel
      have he1480 : (1 : Int) ≠ 0 := by decide +kernel
      have he1481 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1482 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1478 he1479 he1480 he1481
      have he1483 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1441 he1470).trans he1482
      have he1484 : (1 : Int) ≠ 0 := by decide +kernel
      have he1485 : (1 : Int) ≠ 0 := by decide +kernel
      have he1486 : (1 : Int) ≠ 0 := by decide +kernel
      have he1487 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1488 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1484 he1485 he1486 he1487
      have he1489 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1447 he1477).trans he1488
      have he1490 : (1 : Int) ≠ 0 := by decide +kernel
      have he1491 : (1 : Int) ≠ 0 := by decide +kernel
      have he1492 : (1 : Int) ≠ 0 := by decide +kernel
      have he1493 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1494 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1490 he1491 he1492 he1493
      have he1495 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he897 he850).trans he1494
      have he1496 : (1 : Int) ≠ 0 := by decide +kernel
      have he1497 : (1 : Int) ≠ 0 := by decide +kernel
      have he1498 : (1 : Int) ≠ 0 := by decide +kernel
      have he1499 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1500 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1496 he1497 he1498 he1499
      have he1501 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he903 he844).trans he1500
      have he1502 : (0 : Int) < 1 := by decide +kernel
      have he1503 : (0 : Int) < 1 := by decide +kernel
      have he1504 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he1505 : (0 : Rat) ≤ q11RhoFQ 3 := by rw [he150] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1503 he1502 he1504)
      have he1506 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))).lo = (q11RhoFQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))).lo) := by simp only [QI.smul, if_pos he1505]
      have he1507 : (1 : Int) ≠ 0 := by decide +kernel
      have he1508 : (1 : Int) ≠ 0 := by decide +kernel
      have he1509 : (1 : Int) ≠ 0 := by decide +kernel
      have he1510 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1511 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1507 he1508 he1509 he1510
      have he1512 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))).lo = N3.frac (0) 1 := he1506.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he1495).trans he1511)
      have he1513 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))).hi = (q11RhoFQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))).hi) := by simp only [QI.smul, if_pos he1505]
      have he1514 : (1 : Int) ≠ 0 := by decide +kernel
      have he1515 : (1 : Int) ≠ 0 := by decide +kernel
      have he1516 : (1 : Int) ≠ 0 := by decide +kernel
      have he1517 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1518 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1514 he1515 he1516 he1517
      have he1519 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))).hi = N3.frac (0) 1 := he1513.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he1501).trans he1518)
      have he1520 : (1 : Int) ≠ 0 := by decide +kernel
      have he1521 : (1 : Int) ≠ 0 := by decide +kernel
      have he1522 : (1 : Int) ≠ 0 := by decide +kernel
      have he1523 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1524 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1520 he1521 he1522 he1523
      have he1525 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1483 he1512).trans he1524
      have he1526 : (1 : Int) ≠ 0 := by decide +kernel
      have he1527 : (1 : Int) ≠ 0 := by decide +kernel
      have he1528 : (1 : Int) ≠ 0 := by decide +kernel
      have he1529 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1530 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1526 he1527 he1528 he1529
      have he1531 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1489 he1519).trans he1530
      have he1532 : (1 : Int) ≠ 0 := by decide +kernel
      have he1533 : (1 : Int) ≠ 0 := by decide +kernel
      have he1534 : (1 : Int) ≠ 0 := by decide +kernel
      have he1535 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1536 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1532 he1533 he1534 he1535
      have he1537 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he208 he638).trans he1536
      have he1538 : (1 : Int) ≠ 0 := by decide +kernel
      have he1539 : (1 : Int) ≠ 0 := by decide +kernel
      have he1540 : (1 : Int) ≠ 0 := by decide +kernel
      have he1541 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1542 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1538 he1539 he1540 he1541
      have he1543 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he214 he632).trans he1542
      have he1544 : (1 : Int) ≠ 0 := by decide +kernel
      have he1545 : (1 : Int) ≠ 0 := by decide +kernel
      have he1546 : (1 : Int) ≠ 0 := by decide +kernel
      have he1547 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1548 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1544 he1545 he1546 he1547
      have he1549 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he950 he1009).trans he1548
      have he1550 : (1 : Int) ≠ 0 := by decide +kernel
      have he1551 : (1 : Int) ≠ 0 := by decide +kernel
      have he1552 : (1 : Int) ≠ 0 := by decide +kernel
      have he1553 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1554 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1550 he1551 he1552 he1553
      have he1555 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he956 he1003).trans he1554
      have he1556 : (1 : Int) ≠ 0 := by decide +kernel
      have he1557 : (1 : Int) ≠ 0 := by decide +kernel
      have he1558 : (1 : Int) ≠ 0 := by decide +kernel
      have he1559 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1560 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1556 he1557 he1558 he1559
      have he1561 : (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1537 he1549).trans he1560
      have he1562 : (1 : Int) ≠ 0 := by decide +kernel
      have he1563 : (1 : Int) ≠ 0 := by decide +kernel
      have he1564 : (1 : Int) ≠ 0 := by decide +kernel
      have he1565 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1566 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1562 he1563 he1564 he1565
      have he1567 : (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1543 he1555).trans he1566
      have he1568 : (1 : Int) ≠ 0 := by decide +kernel
      have he1569 : (1 : Int) ≠ 0 := by decide +kernel
      have he1570 : (1 : Int) ≠ 0 := by decide +kernel
      have he1571 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1572 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1568 he1569 he1570 he1571
      have he1573 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he685 he956).trans he1572
      have he1574 : (1 : Int) ≠ 0 := by decide +kernel
      have he1575 : (1 : Int) ≠ 0 := by decide +kernel
      have he1576 : (1 : Int) ≠ 0 := by decide +kernel
      have he1577 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1578 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1574 he1575 he1576 he1577
      have he1579 : (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he691 he950).trans he1578
      have he1580 : (1 : Int) ≠ 0 := by decide +kernel
      have he1581 : (1 : Int) ≠ 0 := by decide +kernel
      have he1582 : (1 : Int) ≠ 0 := by decide +kernel
      have he1583 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1584 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1580 he1581 he1582 he1583
      have he1585 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1020 he1573).trans he1584
      have he1586 : (1 : Int) ≠ 0 := by decide +kernel
      have he1587 : (1 : Int) ≠ 0 := by decide +kernel
      have he1588 : (1 : Int) ≠ 0 := by decide +kernel
      have he1589 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1590 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1586 he1587 he1588 he1589
      have he1591 : (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1027 he1579).trans he1590
      have he1592 : (1 : Int) ≠ 0 := by decide +kernel
      have he1593 : (1 : Int) ≠ 0 := by decide +kernel
      have he1594 : (1 : Int) ≠ 0 := by decide +kernel
      have he1595 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1596 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1592 he1593 he1594 he1595
      have he1597 : (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1585 he2).trans he1596
      have he1598 : (1 : Int) ≠ 0 := by decide +kernel
      have he1599 : (1 : Int) ≠ 0 := by decide +kernel
      have he1600 : (1 : Int) ≠ 0 := by decide +kernel
      have he1601 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1602 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1598 he1599 he1600 he1601
      have he1603 : (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1591 he3).trans he1602
      have he1604 : (1 : Int) ≠ 0 := by decide +kernel
      have he1605 : (1 : Int) ≠ 0 := by decide +kernel
      have he1606 : (1 : Int) ≠ 0 := by decide +kernel
      have he1607 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1608 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1604 he1605 he1606 he1607
      have he1609 : (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1561 he1603).trans he1608
      have he1610 : (1 : Int) ≠ 0 := by decide +kernel
      have he1611 : (1 : Int) ≠ 0 := by decide +kernel
      have he1612 : (1 : Int) ≠ 0 := by decide +kernel
      have he1613 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1614 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1610 he1611 he1612 he1613
      have he1615 : (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1567 he1597).trans he1614
      have he1616 : (0 : Int) < 1 := by decide +kernel
      have he1617 : (0 : Int) < 1 := by decide +kernel
      have he1618 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he1619 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1617 he1616 he1618)
      have he1620 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))))).lo = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))).lo) := by simp only [QI.smul, if_pos he1619]
      have he1621 : (1 : Int) ≠ 0 := by decide +kernel
      have he1622 : (1 : Int) ≠ 0 := by decide +kernel
      have he1623 : (1 : Int) ≠ 0 := by decide +kernel
      have he1624 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1625 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1621 he1622 he1623 he1624
      have he1626 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))))).lo = N3.frac (0) 1 := he1620.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he1357).trans he1625)
      have he1627 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))))).hi = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))).hi) := by simp only [QI.smul, if_pos he1619]
      have he1628 : (1 : Int) ≠ 0 := by decide +kernel
      have he1629 : (1 : Int) ≠ 0 := by decide +kernel
      have he1630 : (1 : Int) ≠ 0 := by decide +kernel
      have he1631 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1632 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1628 he1629 he1630 he1631
      have he1633 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a))))))).hi = N3.frac (0) 1 := he1627.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he1363).trans he1632)
      have he1634 : (1 : Int) ≠ 0 := by decide +kernel
      have he1635 : (1 : Int) ≠ 0 := by decide +kernel
      have he1636 : (1 : Int) ≠ 0 := by decide +kernel
      have he1637 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1638 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1634 he1635 he1636 he1637
      have he1639 : (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1609 he1633).trans he1638
      have he1640 : (1 : Int) ≠ 0 := by decide +kernel
      have he1641 : (1 : Int) ≠ 0 := by decide +kernel
      have he1642 : (1 : Int) ≠ 0 := by decide +kernel
      have he1643 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1644 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1640 he1641 he1642 he1643
      have he1645 : (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1615 he1626).trans he1644
      have he1646 : (1 : Int) ≠ 0 := by decide +kernel
      have he1647 : (1 : Int) ≠ 0 := by decide +kernel
      have he1648 : (1 : Int) ≠ 0 := by decide +kernel
      have he1649 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1650 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1646 he1647 he1648 he1649
      have he1651 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1639 he1531).trans he1650
      have he1652 : (1 : Int) ≠ 0 := by decide +kernel
      have he1653 : (1 : Int) ≠ 0 := by decide +kernel
      have he1654 : (1 : Int) ≠ 0 := by decide +kernel
      have he1655 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1656 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1652 he1653 he1654 he1655
      have he1657 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1645 he1525).trans he1656
      have he1658 : (0 : Int) < 1 := by decide +kernel
      have he1659 : (0 : Int) < 1 := by decide +kernel
      have he1660 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he1661 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1659 he1658 he1660)
      have he1662 : (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d)).lo = ((2 : Rat)) * ((q11LiteralEndpointPi082FS48.d).lo) := by simp only [QI.smul, if_pos he1661]
      have he1663 : (1 : Int) ≠ 0 := by decide +kernel
      have he1664 : (1 : Int) ≠ 0 := by decide +kernel
      have he1665 : (1 : Int) ≠ 0 := by decide +kernel
      have he1666 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1667 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1663 he1664 he1665 he1666
      have he1668 : (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d)).lo = N3.frac (0) 1 := he1662.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he160).trans he1667)
      have he1669 : (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d)).hi = ((2 : Rat)) * ((q11LiteralEndpointPi082FS48.d).hi) := by simp only [QI.smul, if_pos he1661]
      have he1670 : (1 : Int) ≠ 0 := by decide +kernel
      have he1671 : (1 : Int) ≠ 0 := by decide +kernel
      have he1672 : (1 : Int) ≠ 0 := by decide +kernel
      have he1673 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1674 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1670 he1671 he1672 he1673
      have he1675 : (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d)).hi = N3.frac (0) 1 := he1669.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he161).trans he1674)
      have he1676 : (1 : Int) ≠ 0 := by decide +kernel
      have he1677 : (1 : Int) ≠ 0 := by decide +kernel
      have he1678 : (1 : Int) ≠ 0 := by decide +kernel
      have he1679 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1680 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1676 he1677 he1678 he1679
      have he1681 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1651 he1675).trans he1680
      have he1682 : (1 : Int) ≠ 0 := by decide +kernel
      have he1683 : (1 : Int) ≠ 0 := by decide +kernel
      have he1684 : (1 : Int) ≠ 0 := by decide +kernel
      have he1685 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1686 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1682 he1683 he1684 he1685
      have he1687 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1657 he1668).trans he1686
      have he1688 : (q11EdgeEndpointPi082D).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082D, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he1689 : (q11EdgeEndpointPi082D).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpointPi082D, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      unfold q11QIFields082
      constructor
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d))).lo = (q11EdgeEndpointPi082D).lo
        exact he1681.trans he1688.symm
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E2.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082E0.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P00.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P05.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P05.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P06.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P06.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P07.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P07.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082P08.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F00.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F01.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F02.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F04.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F04.a))) (QI.add (QI.smul (q11EdgeEndpointPi082Xp) (q11EdgeEndpointPi082F03.l)) (QI.smul (q11EdgeEndpointPi082Yp) (q11EdgeEndpointPi082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpointPi082FS48.d))).hi = (q11EdgeEndpointPi082D).hi
        exact he1687.trans he1689.symm)
theorem q11EdgeEndpointPi082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) = q11EdgeEndpointPi082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) q11EdgeEndpointPi082X q11EdgeEndpointPi082Y q11EdgeEndpointPi082PE q11EdgeEndpointPi082FE q11EdgeEndpointPi082E0 q11EdgeEndpointPi082E2 q11LiteralEndpointPi082FS48 q11EdgeEndpointPi082W
    q11EdgeEndpointPi082X_exact q11EdgeEndpointPi082Y_exact q11EdgeEndpointPi082PE_exact q11EdgeEndpointPi082FE_exact q11EdgeEndpointPi082E0_exact q11EdgeEndpointPi082E2_exact q11LiteralEndpointPi082FS48_exact q11EdgeEndpointPi082WCore_exact

end Li2Lean.P0.Q11Data
end
