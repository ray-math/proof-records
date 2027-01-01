import ProofLab.Abelian.Pair109LM
import ProofLab.Abelian.Pair109MM
import ProofLab.Abelian.Pair109MR
import ProofLab.Abelian.Pair85LM
import ProofLab.Abelian.Pair85MM
import ProofLab.Abelian.Pair85MR
import ProofLab.Abelian.PairUniformLM
import ProofLab.Abelian.PairUniformLR
import ProofLab.Abelian.PairUniformMM
import ProofLab.Abelian.PairUniformMR
import ProofLab.Abelian.PairCheck
import ProofLab.Abelian.PairSound
import ProofLab.Abelian.TablesCheck
import ProofLab.Abelian.Examples
import ProofLab.Abelian.Iteration

/-! All finite checks and the transfer argument meet here. -/
namespace ProofLab.Abelian

theorem uniformScheme : Scheme uniformTable 85 42 14 [KL] [K] [KR] :=
  ⟨round_uniformTable, rfl, rfl, rfl, by decide, uniformLeft, uniformMiddle, uniformRight,
   pairGrid_sound checkUniformLM, pairGrid_sound checkUniformMM, pairGrid_sound checkUniformMR⟩

theorem variableScheme : Scheme table85 85 42 30 L85 [K] R85 :=
  ⟨round_table85, rfl, rfl, rfl, by decide, left85, middle85, right85,
   pairGrid_sound check85LM, pairGrid_sound check85MM, pairGrid_sound check85MR⟩

theorem countingScheme : Scheme table109 109 54 40 L109 K109 R109 :=
  ⟨round_table109, rfl, rfl, rfl, by decide, left109, middle109, right109,
   pairGrid_sound check109LM, pairGrid_sound check109MM, pairGrid_sound check109MR⟩

theorem uniform : Uniform85 := uniformScheme.uniform (pairGrid_sound checkUniformLR)
theorem variableLength : Variable85 := variableScheme.variable85
theorem multiple : Variable109 := countingScheme.variable109

theorem explicit_uniform (w : Word) (hw : 2 ≤ w.length) (ha : Avoids w) :
    let v := build (row w KL K KR) w.length
    v.length = 85 * w.length ∧ Short v 14 := by
  refine ⟨?_,uniform w ha hw⟩
  rw [length_row _ _ _ _ hw, length_K, length_KL, length_KR]
  omega

theorem spectrum_iff (n : ℕ) : Spectrum n ↔ 12 ≤ n :=
  spectrum_iff_of_rows uniform variableLength (fun _ => spectrum_small) n

theorem growth (n : ℕ) (hn : 12 ≤ n) : Growth n :=
  growth_of_rows uniform variableLength (fun _ => spectrum_small) multiple n hn

theorem shortGrowth (n : ℕ) (hn : 219 ≤ n) : ShortGrowth n :=
  shortGrowth_of_rows uniform variableLength (fun _ => spectrum_small) multiple n hn

end ProofLab.Abelian
