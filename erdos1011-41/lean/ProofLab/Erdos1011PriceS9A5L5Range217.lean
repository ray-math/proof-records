import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range217Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range217Table : List Erdos1011PriceWitness := [
  ⟨217, 1, 8, 6, 40⟩,
  ⟨217, 8, 8, 6, 40⟩,
  ⟨217, 9, 6, 8, 64⟩,
  ⟨217, 16, 8, 8, 40⟩,
  ⟨217, 64, 8, 8, 40⟩,
  ⟨217, 65, 6, 8, 64⟩,
  ⟨217, 72, 6, 8, 64⟩,
  ⟨217, 73, 6, 8, 74⟩,
  ⟨217, 80, 6, 8, 64⟩,
  ⟨217, 128, 8, 8, 40⟩,
  ⟨217, 129, 6, 8, 64⟩,
  ⟨217, 136, 6, 8, 64⟩,
  ⟨217, 137, 6, 8, 74⟩,
  ⟨217, 144, 6, 8, 64⟩,
  ⟨217, 192, 6, 8, 64⟩,
  ⟨217, 193, 6, 10, 72⟩,
  ⟨217, 200, 6, 10, 72⟩,
  ⟨217, 201, 6, 10, 68⟩,
  ⟨217, 208, 6, 10, 70⟩,
  ⟨218, 2, 8, 4, 42⟩,
  ⟨218, 8, 8, 6, 44⟩,
  ⟨218, 10, 8, 6, 68⟩,
  ⟨218, 16, 8, 6, 44⟩,
  ⟨218, 18, 8, 6, 68⟩,
  ⟨218, 64, 8, 8, 44⟩,
  ⟨218, 66, 8, 8, 68⟩,
  ⟨218, 72, 6, 8, 70⟩,
  ⟨218, 74, 6, 8, 80⟩,
  ⟨218, 80, 6, 8, 70⟩,
  ⟨218, 82, 6, 8, 80⟩,
  ⟨218, 128, 8, 8, 44⟩,
  ⟨218, 130, 8, 8, 68⟩,
  ⟨218, 136, 6, 8, 70⟩,
  ⟨218, 138, 6, 8, 80⟩,
  ⟨218, 144, 6, 8, 70⟩,
  ⟨218, 146, 6, 8, 80⟩,
  ⟨218, 192, 6, 10, 60⟩,
  ⟨218, 194, 6, 10, 70⟩,
  ⟨218, 200, 4, 10, 66⟩,
  ⟨218, 202, 4, 10, 66⟩,
  ⟨218, 208, 4, 10, 66⟩,
  ⟨218, 210, 4, 10, 66⟩,
  ⟨219, 1, 6, 6, 44⟩,
  ⟨219, 2, 6, 4, 44⟩,
  ⟨219, 8, 6, 4, 44⟩,
  ⟨219, 9, 6, 6, 70⟩,
  ⟨219, 10, 6, 6, 70⟩,
  ⟨219, 16, 6, 6, 44⟩,
  ⟨219, 18, 6, 6, 70⟩,
  ⟨219, 64, 6, 6, 44⟩,
  ⟨219, 65, 6, 8, 70⟩,
  ⟨219, 66, 6, 6, 70⟩,
  ⟨219, 72, 6, 6, 70⟩,
  ⟨219, 73, 5, 8, 86⟩,
  ⟨219, 74, 6, 8, 86⟩,
  ⟨219, 80, 6, 8, 70⟩,
  ⟨219, 82, 5, 8, 86⟩,
  ⟨219, 128, 6, 6, 44⟩,
  ⟨219, 129, 6, 8, 70⟩,
  ⟨219, 130, 6, 6, 70⟩,
  ⟨219, 136, 6, 6, 70⟩,
  ⟨219, 137, 5, 8, 86⟩,
  ⟨219, 138, 6, 8, 86⟩,
  ⟨219, 144, 6, 8, 70⟩,
  ⟨219, 146, 5, 8, 86⟩,
  ⟨219, 192, 6, 8, 70⟩,
  ⟨219, 193, 4, 10, 80⟩,
  ⟨219, 194, 4, 8, 86⟩,
  ⟨219, 200, 4, 8, 86⟩,
  ⟨219, 201, 4, 10, 84⟩,
  ⟨219, 202, 4, 10, 92⟩,
  ⟨219, 208, 4, 10, 80⟩,
  ⟨219, 210, 4, 10, 84⟩]

theorem erdos1011PriceS9A5L5Range217Keys : erdos1011PriceS9A5L5Range217Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range217Domain 217 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range217Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range217Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range217 {R J : Nat}
    (hR : 217 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range217Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range217Keys erdos1011PriceS9A5L5Range217Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range217
