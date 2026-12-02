/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1

def embed000 (j : Fin 8) : Fin 64 :=
  Fin.castAdd 32 (Fin.castAdd 16 (Fin.castAdd 8 j))
def embed001 (j : Fin 8) : Fin 64 :=
  Fin.castAdd 32 (Fin.castAdd 16 (Fin.natAdd 8 j))
def embed010 (j : Fin 8) : Fin 64 :=
  Fin.castAdd 32 (Fin.natAdd 16 (Fin.castAdd 8 j))
def embed011 (j : Fin 8) : Fin 64 :=
  Fin.castAdd 32 (Fin.natAdd 16 (Fin.natAdd 8 j))
def embed100 (j : Fin 8) : Fin 64 :=
  Fin.natAdd 32 (Fin.castAdd 16 (Fin.castAdd 8 j))
def embed101 (j : Fin 8) : Fin 64 :=
  Fin.natAdd 32 (Fin.castAdd 16 (Fin.natAdd 8 j))
def embed110 (j : Fin 8) : Fin 64 :=
  Fin.natAdd 32 (Fin.natAdd 16 (Fin.castAdd 8 j))
def embed111 (j : Fin 8) : Fin 64 :=
  Fin.natAdd 32 (Fin.natAdd 16 (Fin.natAdd 8 j))

theorem split16 {M : Type*} [CommMonoid M] (f : Fin 16 → M) :
    (∏ i : Fin 16, f i) =
      (∏ i : Fin 8, f (Fin.castAdd 8 i)) *
      (∏ i : Fin 8, f (Fin.natAdd 8 i)) :=
  Fin.prod_univ_add (a := 8) (b := 8) f

theorem split32 {M : Type*} [CommMonoid M] (f : Fin 32 → M) :
    (∏ i : Fin 32, f i) =
      ((∏ i : Fin 8, f (Fin.castAdd 16 (Fin.castAdd 8 i))) *
       (∏ i : Fin 8, f (Fin.castAdd 16 (Fin.natAdd 8 i)))) *
      ((∏ i : Fin 8, f (Fin.natAdd 16 (Fin.castAdd 8 i))) *
       (∏ i : Fin 8, f (Fin.natAdd 16 (Fin.natAdd 8 i)))) := by
  rw [Fin.prod_univ_add (a := 16) (b := 16)]
  exact congrArg₂ (fun x y : M => x * y)
    (split16 (fun i => f (Fin.castAdd 16 i)))
    (split16 (fun i => f (Fin.natAdd 16 i)))

theorem split64 {M : Type*} [CommMonoid M] (f : Fin 64 → M) :
    (∏ i : Fin 64, f i) =
      (((∏ i : Fin 8, f (embed000 i)) * (∏ i : Fin 8, f (embed001 i))) *
       ((∏ i : Fin 8, f (embed010 i)) * (∏ i : Fin 8, f (embed011 i)))) *
      (((∏ i : Fin 8, f (embed100 i)) * (∏ i : Fin 8, f (embed101 i))) *
       ((∏ i : Fin 8, f (embed110 i)) * (∏ i : Fin 8, f (embed111 i)))) := by
  rw [Fin.prod_univ_add (a := 32) (b := 32)]
  exact congrArg₂ (fun x y : M => x * y)
    (split32 (fun i => f (Fin.castAdd 32 i)))
    (split32 (fun i => f (Fin.natAdd 32 i)))

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
