import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3
-- Re-wrapped proof: the statement of this step is identical to the merged step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1
-- (proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.lean, PR 49944 by @DPS0340). Only the import and the target name were changed;
-- all credit for the mathematics and the Lean proof goes to the original author.
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1

Credit: @DPS0340
-/

namespace Proof101Rescue49929H1

theorem h1 : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro I f M hM
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hM
    _ = M * I.card := by simp [mul_comm]

end Proof101Rescue49929H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H1 :=
  Proof101Rescue49929H1.h1
