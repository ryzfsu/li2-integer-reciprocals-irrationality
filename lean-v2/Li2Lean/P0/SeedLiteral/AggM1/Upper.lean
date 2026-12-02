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

theorem uMat_upper : uMat.IsUpperTriangular := by
  intro i j hij
  fin_cases i
  · exact Root089SeedAggM1.upperRow00 j hij
  · exact Root089SeedAggM1.upperRow01 j hij
  · exact Root089SeedAggM1.upperRow02 j hij
  · exact Root089SeedAggM1.upperRow03 j hij
  · exact Root089SeedAggM1.upperRow04 j hij
  · exact Root089SeedAggM1.upperRow05 j hij
  · exact Root089SeedAggM1.upperRow06 j hij
  · exact Root089SeedAggM1.upperRow07 j hij
  · exact Root089SeedAggM1.upperRow08 j hij
  · exact Root089SeedAggM1.upperRow09 j hij
  · exact Root089SeedAggM1.upperRow10 j hij
  · exact Root089SeedAggM1.upperRow11 j hij
  · exact Root089SeedAggM1.upperRow12 j hij
  · exact Root089SeedAggM1.upperRow13 j hij
  · exact Root089SeedAggM1.upperRow14 j hij
  · exact Root089SeedAggM1.upperRow15 j hij
  · exact Root089SeedAggM1.upperRow16 j hij
  · exact Root089SeedAggM1.upperRow17 j hij
  · exact Root089SeedAggM1.upperRow18 j hij
  · exact Root089SeedAggM1.upperRow19 j hij
  · exact Root089SeedAggM1.upperRow20 j hij
  · exact Root089SeedAggM1.upperRow21 j hij
  · exact Root089SeedAggM1.upperRow22 j hij
  · exact Root089SeedAggM1.upperRow23 j hij
  · exact Root089SeedAggM1.upperRow24 j hij
  · exact Root089SeedAggM1.upperRow25 j hij
  · exact Root089SeedAggM1.upperRow26 j hij
  · exact Root089SeedAggM1.upperRow27 j hij
  · exact Root089SeedAggM1.upperRow28 j hij
  · exact Root089SeedAggM1.upperRow29 j hij
  · exact Root089SeedAggM1.upperRow30 j hij
  · exact Root089SeedAggM1.upperRow31 j hij
  · exact Root089SeedAggM1.upperRow32 j hij
  · exact Root089SeedAggM1.upperRow33 j hij
  · exact Root089SeedAggM1.upperRow34 j hij
  · exact Root089SeedAggM1.upperRow35 j hij
  · exact Root089SeedAggM1.upperRow36 j hij
  · exact Root089SeedAggM1.upperRow37 j hij
  · exact Root089SeedAggM1.upperRow38 j hij
  · exact Root089SeedAggM1.upperRow39 j hij
  · exact Root089SeedAggM1.upperRow40 j hij
  · exact Root089SeedAggM1.upperRow41 j hij
  · exact Root089SeedAggM1.upperRow42 j hij
  · exact Root089SeedAggM1.upperRow43 j hij
  · exact Root089SeedAggM1.upperRow44 j hij
  · exact Root089SeedAggM1.upperRow45 j hij
  · exact Root089SeedAggM1.upperRow46 j hij
  · exact Root089SeedAggM1.upperRow47 j hij
  · exact Root089SeedAggM1.upperRow48 j hij
  · exact Root089SeedAggM1.upperRow49 j hij
  · exact Root089SeedAggM1.upperRow50 j hij
  · exact Root089SeedAggM1.upperRow51 j hij
  · exact Root089SeedAggM1.upperRow52 j hij
  · exact Root089SeedAggM1.upperRow53 j hij
  · exact Root089SeedAggM1.upperRow54 j hij
  · exact Root089SeedAggM1.upperRow55 j hij
  · exact Root089SeedAggM1.upperRow56 j hij
  · exact Root089SeedAggM1.upperRow57 j hij
  · exact Root089SeedAggM1.upperRow58 j hij
  · exact Root089SeedAggM1.upperRow59 j hij
  · exact Root089SeedAggM1.upperRow60 j hij
  · exact Root089SeedAggM1.upperRow61 j hij
  · exact Root089SeedAggM1.upperRow62 j hij
  · exact Root089SeedAggM1.upperRow63 j hij

end Li2Lean.P0.SeedLiteral
end
