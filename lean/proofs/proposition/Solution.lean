-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Divergence.UmegakiChannelSupportedExtension

open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Divergence.UmegakiChannelSupportedExtension

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨A, B, fA, dA, fB, dB, Φ, hΦ, h⟩
  letI := fA
  letI := dA
  letI := fB
  letI := dB
  let N : QuantumChannel A B := ⟨Φ, hΦ⟩
  change completeCoefficient N < conditionalCoefficient N at h
  exact (ne_of_lt h) (conditionalCoefficient_eq_completeCoefficient N).symm
