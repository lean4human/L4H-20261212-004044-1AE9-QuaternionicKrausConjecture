import Target
import EntropyBound

open QuaternionEntropy

theorem wishpool_solution : wishpool_target_prop := by
  intro Q _ _ _ B h₁ h₂ h₃ h₄ h₅ h₆ h₇ Ω Δ _ _ μ ν τ ω hτM hωM hτP hωP hτ hω x hx hxτ hxω
  let h : InnerLaws B := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact quaternion_entropy h μ ν τ ω hτM hωM hτP hωP hτ hω x hx hxτ hxω
