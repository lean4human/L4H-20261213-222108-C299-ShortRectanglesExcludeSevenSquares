import Target

private theorem vertical_separation {h w : ℕ} {tiles : Finset SquareTile} {a b : SquareTile}
    (tiling : SquareTiling h w tiles) (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    {x : ℝ} (hxa : a.left ≤ x ∧ x < a.left + a.side)
    (hxb : b.left ≤ x ∧ x < b.left + b.side) :
    a.bottom + a.side ≤ b.bottom ∨ b.bottom + b.side ≤ a.bottom := by
  by_contra! hoverlap
  obtain ⟨has, hal, hab, haw, hah⟩ := tiling.1 a ha
  obtain ⟨hbs, hbl, hbb, hbw, hbh⟩ := tiling.1 b hb
  let y := max a.bottom b.bottom
  have haSide : (0 : ℝ) < a.side := by exact_mod_cast has
  have hbSide : (0 : ℝ) < b.side := by exact_mod_cast hbs
  have hyA : y < a.bottom + a.side := max_lt (by linarith) hoverlap.1
  have hyB : y < b.bottom + b.side := max_lt hoverlap.2 (by linarith)
  obtain ⟨c, _, hunique⟩ := tiling.2 x y
    (hal.trans hxa.1) (hxa.2.trans_le haw)
    (hab.trans (le_max_left _ _)) (hyA.trans_le hah)
  have hac := hunique a ⟨ha, hxa.1, hxa.2, le_max_left _ _, hyA⟩
  have hbc := hunique b ⟨hb, hxb.1, hxb.2, le_max_right _ _, hyB⟩
  exact hne (hac.trans hbc.symm)

theorem wishpool_solution : wishpool_target_prop := by
  intro h w hh hn tiles htiling hmin a ha hSeven
  obtain ⟨_, hal, hab, haw, hah⟩ := htiling.1 a ha
  have ha7 : (a.side : ℝ) = 7 := by exact_mod_cast hSeven
  have hreal : (7 : ℝ) ≤ h := by linarith
  have hnat : 7 ≤ h := by exact_mod_cast hreal
  have h8 : h = 8 := by omega
  subst h
  norm_num at hah
  have hleft : a.left < (w : ℝ) := by linarith
  have hxa : a.left ≤ a.left ∧ a.left < a.left + a.side :=
    ⟨le_rfl, by linarith⟩
  by_cases hbelow : 0 < a.bottom
  · obtain ⟨b, ⟨hb, hbx₁, hbx₂, hby₁, hby₂⟩, _⟩ :=
      htiling.2 a.left 0 hal hleft le_rfl (by norm_num)
    have hne : a ≠ b := fun heq => by rw [← heq] at hby₁; linarith
    obtain ⟨_, _, hbb, _, hbh⟩ := htiling.1 b hb
    norm_num at hbh
    have hb2 : (2 : ℝ) ≤ b.side := by exact_mod_cast hmin b hb
    rcases vertical_separation htiling ha hb hne hxa ⟨hbx₁, hbx₂⟩ with hord | hord
    · linarith
    · linarith
  · have haBottom : a.bottom = 0 := by linarith
    obtain ⟨b, ⟨hb, hbx₁, hbx₂, hby₁, hby₂⟩, _⟩ :=
      htiling.2 a.left 7 hal hleft (by norm_num) (by norm_num)
    have hne : a ≠ b := fun heq => by rw [← heq] at hby₂; linarith
    obtain ⟨_, _, hbb, _, hbh⟩ := htiling.1 b hb
    norm_num at hbh
    have hb2 : (2 : ℝ) ≤ b.side := by exact_mod_cast hmin b hb
    rcases vertical_separation htiling ha hb hne hxa ⟨hbx₁, hbx₂⟩ with hord | hord
    · linarith
    · linarith
