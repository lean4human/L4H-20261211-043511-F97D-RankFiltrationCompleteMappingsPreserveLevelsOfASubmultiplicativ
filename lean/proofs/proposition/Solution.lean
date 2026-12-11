import Target

/-- If `f ≤ g ∘ σ` pointwise for a permutation `σ` of a finite type, then equality holds
pointwise: both sides have the same sum. -/
theorem wishpool_le_comp_equiv_eq {S : Type} [Fintype S] (σ : S ≃ S) (f : S → ℤ)
    (h : ∀ x, f (σ x) ≤ f x) : ∀ x, f (σ x) = f x := by
  have hsum : (∑ x, f (σ x)) = ∑ x, f x := Equiv.sum_comp σ f
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun x _ => h x)).1 hsum
  intro x
  exact this x (Finset.mem_univ x)

theorem wishpool_solution : wishpool_target_prop := by
  intro S _ _ ℓ hℓ α hθ x
  haveI : Fintype S := Fintype.ofFinite S
  let θ : S ≃ S := Equiv.ofBijective (fun x => x * α x) hθ
  have hθx : ∀ y, θ y = y * α y := fun y => rfl
  -- `ℓ ∘ θ ≤ ℓ` pointwise, hence equality.
  have hθle : ∀ y, ℓ (θ y) ≤ ℓ y := fun y => by
    rw [hθx]; exact (hℓ y (α y)).trans (min_le_left _ _)
  have hθeq := wishpool_le_comp_equiv_eq θ ℓ hθle
  -- `ℓ ≤ ℓ ∘ α` pointwise, hence equality.
  have hαge : ∀ y, ℓ y ≤ ℓ (α y) := fun y => by
    calc ℓ y = ℓ (θ y) := (hθeq y).symm
      _ = ℓ (y * α y) := by rw [hθx]
      _ ≤ ℓ (α y) := (hℓ y (α y)).trans (min_le_right _ _)
  have hαeq := wishpool_le_comp_equiv_eq α (fun y => -ℓ y) (fun y => neg_le_neg (hαge y))
  refine ⟨?_, ?_⟩
  · have := hαeq x
    simpa using this
  · rw [← hθx]; exact hθeq x
