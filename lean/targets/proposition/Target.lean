import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

structure NandiMUB.Setting (d : ℕ) where
  A : Matrix (Fin d) (Fin d) ℂ
  A' : Matrix (Fin d) (Fin d) ℂ
  B : Matrix (Fin d) (Fin d) ℂ
  B' : Matrix (Fin d) (Fin d) ℂ
  hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ
  hA' : A' ∈ Matrix.unitaryGroup (Fin d) ℂ
  hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ
  hB' : B' ∈ Matrix.unitaryGroup (Fin d) ℂ
  mubA : ∀ i j, Complex.normSq ((Aᴴ * A') i j) = 1 / d
  mubB : ∀ i j, Complex.normSq ((Bᴴ * B') i j) = 1 / d

def NandiMUB.prodVec {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) : Fin d × Fin d → ℂ :=
  fun x => X x.1 i * Y x.2 i

def NandiMUB.I2 {d : ℕ} (s : NandiMUB.Setting d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (∑ i, (star (NandiMUB.prodVec s.A s.B i) ⬝ᵥ (ρ *ᵥ NandiMUB.prodVec s.A s.B i)).re) +
  (∑ i, (star (NandiMUB.prodVec s.A' s.B' i) ⬝ᵥ (ρ *ᵥ NandiMUB.prodVec s.A' s.B' i)).re)

noncomputable def NandiMUB.I2max {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  ⨆ s : NandiMUB.Setting d, NandiMUB.I2 s ρ

def NandiMUB.branch {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.kronecker E 1 * ρ * (Matrix.kronecker E 1)ᴴ

def NandiMUB.claimFixed : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (s : NandiMUB.Setting d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (E₁ E₂ : Matrix (Fin d) (Fin d) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → E₁ᴴ * E₁ + E₂ᴴ * E₂ = 1 →
      NandiMUB.I2 s (NandiMUB.branch E₁ ρ) + NandiMUB.I2 s (NandiMUB.branch E₂ ρ) ≤
        NandiMUB.I2 s ρ

def NandiMUB.claimOptimized : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (E₁ E₂ : Matrix (Fin d) (Fin d) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → E₁ᴴ * E₁ + E₂ᴴ * E₂ = 1 →
      NandiMUB.I2max (NandiMUB.branch E₁ ρ) + NandiMUB.I2max (NandiMUB.branch E₂ ρ) ≤
        NandiMUB.I2max ρ

def wishpool_target_prop : Prop := NandiMUB.claimFixed ∨ NandiMUB.claimOptimized
