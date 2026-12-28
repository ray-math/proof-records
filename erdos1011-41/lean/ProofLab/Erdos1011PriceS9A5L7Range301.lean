import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range301Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range301Table : List Erdos1011PriceWitness := [
  ⟨301, 1, 8, 4, 40⟩,
  ⟨301, 4, 8, 6, 42⟩,
  ⟨301, 5, 6, 6, 66⟩,
  ⟨301, 8, 8, 6, 42⟩,
  ⟨301, 9, 6, 6, 64⟩,
  ⟨301, 32, 8, 4, 40⟩,
  ⟨301, 33, 8, 6, 62⟩,
  ⟨301, 36, 6, 6, 64⟩,
  ⟨301, 37, 6, 6, 74⟩,
  ⟨301, 40, 6, 6, 66⟩,
  ⟨301, 41, 6, 6, 74⟩,
  ⟨301, 256, 6, 8, 38⟩,
  ⟨301, 257, 6, 8, 58⟩,
  ⟨301, 260, 4, 8, 58⟩,
  ⟨301, 261, 4, 8, 66⟩,
  ⟨301, 264, 4, 8, 58⟩,
  ⟨301, 265, 4, 8, 64⟩,
  ⟨301, 288, 6, 8, 58⟩,
  ⟨301, 289, 6, 8, 66⟩,
  ⟨301, 292, 4, 8, 64⟩,
  ⟨301, 293, 4, 8, 66⟩,
  ⟨301, 296, 4, 8, 66⟩,
  ⟨301, 297, 4, 8, 66⟩,
  ⟨302, 2, 6, 6, 40⟩,
  ⟨302, 4, 6, 8, 38⟩,
  ⟨302, 8, 8, 6, 38⟩,
  ⟨302, 10, 6, 6, 60⟩,
  ⟨302, 32, 8, 4, 38⟩,
  ⟨302, 34, 6, 6, 58⟩,
  ⟨302, 36, 6, 8, 58⟩,
  ⟨302, 40, 6, 6, 60⟩,
  ⟨302, 42, 6, 8, 68⟩,
  ⟨302, 256, 6, 8, 38⟩,
  ⟨302, 258, 6, 8, 58⟩,
  ⟨302, 260, 6, 8, 58⟩,
  ⟨302, 264, 6, 8, 58⟩,
  ⟨302, 266, 6, 8, 68⟩,
  ⟨302, 288, 6, 8, 58⟩,
  ⟨302, 290, 6, 8, 66⟩,
  ⟨302, 292, 4, 8, 68⟩,
  ⟨302, 296, 6, 8, 68⟩,
  ⟨302, 298, 6, 8, 68⟩,
  ⟨303, 1, 6, 4, 42⟩,
  ⟨303, 2, 6, 6, 42⟩,
  ⟨303, 4, 6, 6, 42⟩,
  ⟨303, 5, 6, 6, 68⟩,
  ⟨303, 8, 6, 4, 42⟩,
  ⟨303, 9, 6, 6, 66⟩,
  ⟨303, 10, 6, 6, 68⟩,
  ⟨303, 32, 6, 2, 40⟩,
  ⟨303, 33, 6, 4, 66⟩,
  ⟨303, 34, 6, 6, 66⟩,
  ⟨303, 36, 6, 6, 66⟩,
  ⟨303, 37, 5, 6, 82⟩,
  ⟨303, 40, 6, 4, 66⟩,
  ⟨303, 41, 6, 6, 80⟩,
  ⟨303, 42, 5, 6, 82⟩,
  ⟨303, 256, 6, 6, 42⟩,
  ⟨303, 257, 6, 6, 68⟩,
  ⟨303, 258, 4, 8, 64⟩,
  ⟨303, 260, 4, 8, 64⟩,
  ⟨303, 261, 4, 8, 76⟩,
  ⟨303, 264, 6, 6, 68⟩,
  ⟨303, 265, 4, 8, 80⟩,
  ⟨303, 266, 4, 8, 76⟩,
  ⟨303, 288, 6, 6, 66⟩,
  ⟨303, 289, 4, 6, 82⟩,
  ⟨303, 290, 4, 8, 76⟩,
  ⟨303, 292, 4, 8, 76⟩,
  ⟨303, 293, 4, 8, 82⟩,
  ⟨303, 296, 4, 6, 82⟩,
  ⟨303, 297, 4, 8, 86⟩,
  ⟨303, 298, 4, 8, 82⟩,
  ⟨304, 16, 8, 8, 26⟩,
  ⟨304, 32, 8, 8, 26⟩,
  ⟨304, 256, 8, 8, 26⟩,
  ⟨304, 272, 8, 10, 36⟩,
  ⟨304, 288, 8, 10, 36⟩]

theorem erdos1011PriceS9A5L7Range301Keys : erdos1011PriceS9A5L7Range301Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range301Domain 301 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range301Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range301Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range301 {R J : Nat}
    (hR : 301 ≤ R ∧ R < 305) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range301Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range301Keys erdos1011PriceS9A5L7Range301Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range301
