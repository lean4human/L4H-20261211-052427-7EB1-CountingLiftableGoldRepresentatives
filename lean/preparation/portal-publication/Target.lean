import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
    ∀ m s : Nat, 2 ≤ m → Odd m → 1 ≤ s → Nat.Coprime s m →
      Fintype.card K = 2 ^ m →
      let q : Nat := 2 ^ m
      let linearized (a : Fin m → K) (x : K) : K :=
        Finset.sum Finset.univ (fun j : Fin m => a j * x ^ (2 ^ j.val : Nat))
      let gold (x : K) : K := x ^ (2 ^ s + 1 : Nat)
      let input (a : Fin m → K) (x : K) : K := gold (linearized a x)
      let Constraint := Sum K { z : K // z ≠ 0 }
      let row (a : Fin m → K) (c : Constraint) (j : Fin m) : K :=
        match c with
        | Sum.inl x =>
          Finset.sum Finset.univ
            (fun y : K => input a y ^ (2 ^ j.val : Nat) * (x - y) ^ (q - 2))
        | Sum.inr z => z.val ^ (2 ^ j.val : Nat)
      let rank (a : Fin m → K) (selected : Finset Constraint) : Nat :=
        Module.finrank K (Submodule.span K (row a '' (selected : Set Constraint)))
      let stabilizer : Nat :=
        Nat.card { a : Fin m → K //
          Function.Bijective (linearized a) ∧
          ∀ x y z : K, input a x + input a y = input a z → gold x + gold y = gold z }
      let weightedCount : ℤ :=
        Finset.sum (Finset.univ : Finset (Fin m → K)) (fun a =>
          if (Finset.univ.image (linearized a)).card = q then
            Finset.sum (Finset.powerset (Finset.univ : Finset Constraint)) (fun selected =>
              (-1 : ℤ) ^ selected.card * (q : ℤ) ^ (m - rank a selected))
          else 0)
      let represents (a b : Fin m → K) (P : Polynomial K) : Prop :=
        Function.Bijective (linearized a) ∧ Function.Bijective (linearized b) ∧
        P.natDegree < q ∧ ∀ x : K, P.eval x = linearized b (input a x)
      let count : Nat :=
        Nat.card { P : Polynomial K //
          (∃ a b : Fin m → K, represents a b P) ∧ ∀ x : K, P.derivative.eval x ≠ 0 }
      (∀ (a b : Fin m → K) (P : Polynomial K), represents a b P →
        ((∀ x : K, P.derivative.eval x ≠ 0) ↔
          ∀ x : K, Finset.sum Finset.univ (fun j : Fin m => row a (Sum.inl x) j * b j) ≠ 0)) ∧
      0 < stabilizer ∧ (count : ℤ) * (stabilizer : ℤ) = weightedCount
