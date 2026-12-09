import Target

open scoped Pointwise

/-- The geometric progression `{1, 2}` fails to attain the displayed expression. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro equalityCharacterization
  let A : Finset ℕ := {1, 2}
  have positive : ∀ a ∈ A, 0 < a := by
    intro a ha
    have choices : a = 1 ∨ a = 2 := by simpa [A] using ha
    rcases choices with rfl | rfl <;> decide
  have size : A.card = 2 := by decide
  have progression : obryantGeometricProgression A := by
    refine ⟨1, 2, by decide, by decide, ?_⟩
    rw [size, show (2 : ℕ) = 1 + 1 by rfl, Finset.range_add_one, Finset.range_one]
    simp only [Finset.image_insert, Finset.image_singleton]
    decide +kernel
  have sums : (A + A).card = 3 := by decide
  have products : (A * A).card = 3 := by decide
  have equal := (equalityCharacterization A positive).mpr progression
  change (A + A).card * (A * A).card ^ 2 =
    (A.card * (A.card + 1) / 2) * (2 * A.card + 1) ^ 2 at equal
  rw [size, sums, products] at equal
  exact (by decide : (27 : ℕ) ≠ 75) equal
