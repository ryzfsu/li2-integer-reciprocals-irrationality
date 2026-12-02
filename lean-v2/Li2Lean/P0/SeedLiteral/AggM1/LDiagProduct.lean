/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge00
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge01
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge02
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge03
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge04
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge05
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge06
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge07
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge08
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge09
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge10
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge11
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge12
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge13
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge14
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge15
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge16
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge17
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge18
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge19
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge20
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge21
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge22
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge23
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge24
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge25
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge26
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge27
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge28
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge29
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge30
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge31
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge32
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge33
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge34
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge35
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge36
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge37
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge38
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge39
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge40
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge41
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge42
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge43
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge44
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge45
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge46
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge47
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge48
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge49
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge50
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge51
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge52
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge53
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge54
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge55
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge56
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge57
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge58
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge59
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge60
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge61
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge62
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge63

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lDiagPointwise : ∀ i : Fin 64, lMat i i = 1 := by
  intro i
  fin_cases i
  · exact lDiag00
  · exact lDiag01
  · exact lDiag02
  · exact lDiag03
  · exact lDiag04
  · exact lDiag05
  · exact lDiag06
  · exact lDiag07
  · exact lDiag08
  · exact lDiag09
  · exact lDiag10
  · exact lDiag11
  · exact lDiag12
  · exact lDiag13
  · exact lDiag14
  · exact lDiag15
  · exact lDiag16
  · exact lDiag17
  · exact lDiag18
  · exact lDiag19
  · exact lDiag20
  · exact lDiag21
  · exact lDiag22
  · exact lDiag23
  · exact lDiag24
  · exact lDiag25
  · exact lDiag26
  · exact lDiag27
  · exact lDiag28
  · exact lDiag29
  · exact lDiag30
  · exact lDiag31
  · exact lDiag32
  · exact lDiag33
  · exact lDiag34
  · exact lDiag35
  · exact lDiag36
  · exact lDiag37
  · exact lDiag38
  · exact lDiag39
  · exact lDiag40
  · exact lDiag41
  · exact lDiag42
  · exact lDiag43
  · exact lDiag44
  · exact lDiag45
  · exact lDiag46
  · exact lDiag47
  · exact lDiag48
  · exact lDiag49
  · exact lDiag50
  · exact lDiag51
  · exact lDiag52
  · exact lDiag53
  · exact lDiag54
  · exact lDiag55
  · exact lDiag56
  · exact lDiag57
  · exact lDiag58
  · exact lDiag59
  · exact lDiag60
  · exact lDiag61
  · exact lDiag62
  · exact lDiag63

theorem lDiagProduct : (∏ i : Fin 64, lMat i i) = 1 := by
  calc
    _ = ∏ _i : Fin 64, (1 : F) := by
      apply Finset.prod_congr rfl
      intro i _hi
      exact lDiagPointwise i
    _ = 1 := by simp only [Finset.prod_const_one]

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
