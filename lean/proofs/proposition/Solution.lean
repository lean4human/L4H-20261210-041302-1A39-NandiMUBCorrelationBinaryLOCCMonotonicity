-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Entanglement.NandiMutualPredictabilityLOCCRefutation

open D5.S3.Quantum.Entanglement.NandiMutualPredictabilityLOCCRefutation

private def toTargetSetting {d : ℕ} (s : Setting d) : NandiMUB.Setting d :=
  ⟨s.A, s.A', s.B, s.B', s.hA, s.hA', s.hB, s.hB', s.mubA, s.mubB⟩

private def toUpstreamSetting {d : ℕ} (s : NandiMUB.Setting d) : Setting d :=
  ⟨s.A, s.A', s.B, s.B', s.hA, s.hA', s.hB, s.hB', s.mubA, s.mubB⟩

private theorem upstreamI2max_eq {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    I2max ρ = NandiMUB.I2max ρ := by
  change sSup (Set.range (fun s : Setting d => I2 s ρ)) =
    sSup (Set.range (fun s : NandiMUB.Setting d => NandiMUB.I2 s ρ))
  apply congrArg (sSup : Set ℝ → ℝ)
  apply Set.ext
  intro x
  change (∃ s : Setting d, I2 s ρ = x) ↔
    (∃ s : NandiMUB.Setting d, NandiMUB.I2 s ρ = x)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨toTargetSetting s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨toUpstreamSetting s, hs⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change NandiMUB.claimFixed ∨ NandiMUB.claimOptimized at h
  refine D5.S3.Quantum.Entanglement.NandiMutualPredictabilityLOCCRefutation.result ?_
  change claimFixed ∨ claimOptimized
  rcases h with hFixed | hOptimized
  · left
    intro d hd s ρ E₁ E₂ hρ htrace hE
    exact hFixed d hd (toTargetSetting s) ρ E₁ E₂ hρ htrace hE
  · right
    intro d hd ρ E₁ E₂ hρ htrace hE
    simpa only [upstreamI2max_eq, branch, NandiMUB.branch] using
      hOptimized d hd ρ E₁ E₂ hρ htrace hE
