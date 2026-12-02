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
namespace Li2Lean.P0.SeedLiteral
set_option maxRecDepth 1000000

theorem lMat_lower : lMat.IsLowerTriangular := by
  intro i j hij
  fin_cases i
  · exact Root089SeedAggM1.lowerRow00 j hij
  · exact Root089SeedAggM1.lowerRow01 j hij
  · exact Root089SeedAggM1.lowerRow02 j hij
  · exact Root089SeedAggM1.lowerRow03 j hij
  · exact Root089SeedAggM1.lowerRow04 j hij
  · exact Root089SeedAggM1.lowerRow05 j hij
  · exact Root089SeedAggM1.lowerRow06 j hij
  · exact Root089SeedAggM1.lowerRow07 j hij
  · exact Root089SeedAggM1.lowerRow08 j hij
  · exact Root089SeedAggM1.lowerRow09 j hij
  · exact Root089SeedAggM1.lowerRow10 j hij
  · exact Root089SeedAggM1.lowerRow11 j hij
  · exact Root089SeedAggM1.lowerRow12 j hij
  · exact Root089SeedAggM1.lowerRow13 j hij
  · exact Root089SeedAggM1.lowerRow14 j hij
  · exact Root089SeedAggM1.lowerRow15 j hij
  · exact Root089SeedAggM1.lowerRow16 j hij
  · exact Root089SeedAggM1.lowerRow17 j hij
  · exact Root089SeedAggM1.lowerRow18 j hij
  · exact Root089SeedAggM1.lowerRow19 j hij
  · exact Root089SeedAggM1.lowerRow20 j hij
  · exact Root089SeedAggM1.lowerRow21 j hij
  · exact Root089SeedAggM1.lowerRow22 j hij
  · exact Root089SeedAggM1.lowerRow23 j hij
  · exact Root089SeedAggM1.lowerRow24 j hij
  · exact Root089SeedAggM1.lowerRow25 j hij
  · exact Root089SeedAggM1.lowerRow26 j hij
  · exact Root089SeedAggM1.lowerRow27 j hij
  · exact Root089SeedAggM1.lowerRow28 j hij
  · exact Root089SeedAggM1.lowerRow29 j hij
  · exact Root089SeedAggM1.lowerRow30 j hij
  · exact Root089SeedAggM1.lowerRow31 j hij
  · exact Root089SeedAggM1.lowerRow32 j hij
  · exact Root089SeedAggM1.lowerRow33 j hij
  · exact Root089SeedAggM1.lowerRow34 j hij
  · exact Root089SeedAggM1.lowerRow35 j hij
  · exact Root089SeedAggM1.lowerRow36 j hij
  · exact Root089SeedAggM1.lowerRow37 j hij
  · exact Root089SeedAggM1.lowerRow38 j hij
  · exact Root089SeedAggM1.lowerRow39 j hij
  · exact Root089SeedAggM1.lowerRow40 j hij
  · exact Root089SeedAggM1.lowerRow41 j hij
  · exact Root089SeedAggM1.lowerRow42 j hij
  · exact Root089SeedAggM1.lowerRow43 j hij
  · exact Root089SeedAggM1.lowerRow44 j hij
  · exact Root089SeedAggM1.lowerRow45 j hij
  · exact Root089SeedAggM1.lowerRow46 j hij
  · exact Root089SeedAggM1.lowerRow47 j hij
  · exact Root089SeedAggM1.lowerRow48 j hij
  · exact Root089SeedAggM1.lowerRow49 j hij
  · exact Root089SeedAggM1.lowerRow50 j hij
  · exact Root089SeedAggM1.lowerRow51 j hij
  · exact Root089SeedAggM1.lowerRow52 j hij
  · exact Root089SeedAggM1.lowerRow53 j hij
  · exact Root089SeedAggM1.lowerRow54 j hij
  · exact Root089SeedAggM1.lowerRow55 j hij
  · exact Root089SeedAggM1.lowerRow56 j hij
  · exact Root089SeedAggM1.lowerRow57 j hij
  · exact Root089SeedAggM1.lowerRow58 j hij
  · exact Root089SeedAggM1.lowerRow59 j hij
  · exact Root089SeedAggM1.lowerRow60 j hij
  · exact Root089SeedAggM1.lowerRow61 j hij
  · exact Root089SeedAggM1.lowerRow62 j hij
  · exact Root089SeedAggM1.lowerRow63 j hij

end Li2Lean.P0.SeedLiteral
end
