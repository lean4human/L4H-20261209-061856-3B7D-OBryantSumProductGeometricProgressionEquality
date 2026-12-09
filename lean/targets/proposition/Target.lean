import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Rat.Defs

open scoped Pointwise

/-- A finite geometric progression listed in increasing order. The empty range
    represents the empty set, and the common ratio is unrestricted above 1 for a singleton. -/
def obryantGeometricProgression (A : Finset ℕ) : Prop :=
  ∃ a : ℕ, ∃ r : ℚ, 0 < a ∧ 1 < r ∧
    A.image (fun x : ℕ => (x : ℚ)) = (Finset.range A.card).image (fun i => (a : ℚ) * r ^ i)

/-- O’Bryant’s Conjecture 1, arXiv:2411.08139v2, p. 2, equality clause. -/
def wishpool_target_prop : Prop :=
  ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) →
    let n := A.card
    ((A + A).card * (A * A).card ^ 2 = (n * (n + 1) / 2) * (2 * n + 1) ^ 2) ↔
      obryantGeometricProgression A
