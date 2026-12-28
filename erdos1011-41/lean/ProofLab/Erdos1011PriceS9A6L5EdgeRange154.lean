import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange154Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange154Table : List Erdos1011PriceWitness := [
  ⟨154, 2, 10, 6, 40⟩,
  ⟨154, 8, 10, 8, 42⟩,
  ⟨154, 10, 10, 8, 62⟩,
  ⟨154, 16, 10, 8, 42⟩,
  ⟨154, 18, 10, 8, 62⟩,
  ⟨154, 128, 8, 10, 40⟩,
  ⟨154, 130, 8, 10, 58⟩,
  ⟨154, 136, 8, 10, 58⟩,
  ⟨154, 138, 8, 10, 62⟩,
  ⟨154, 144, 8, 10, 58⟩,
  ⟨154, 146, 8, 10, 62⟩,
  ⟨155, 1, 8, 8, 46⟩,
  ⟨155, 2, 8, 6, 46⟩,
  ⟨155, 8, 8, 6, 46⟩,
  ⟨155, 9, 8, 8, 72⟩,
  ⟨155, 10, 8, 8, 72⟩,
  ⟨155, 16, 8, 8, 46⟩,
  ⟨155, 18, 8, 8, 72⟩,
  ⟨155, 128, 8, 8, 46⟩,
  ⟨155, 129, 8, 10, 72⟩,
  ⟨155, 130, 8, 8, 72⟩,
  ⟨155, 136, 8, 8, 72⟩,
  ⟨155, 137, 6, 10, 84⟩,
  ⟨155, 138, 8, 10, 84⟩,
  ⟨155, 144, 8, 10, 72⟩,
  ⟨155, 146, 6, 10, 84⟩,
  ⟨156, 4, 10, 8, 40⟩,
  ⟨156, 8, 10, 10, 40⟩,
  ⟨156, 16, 10, 8, 40⟩,
  ⟨156, 20, 8, 10, 60⟩,
  ⟨156, 128, 10, 10, 40⟩,
  ⟨156, 132, 8, 10, 60⟩,
  ⟨156, 136, 8, 10, 60⟩,
  ⟨156, 144, 8, 10, 60⟩,
  ⟨156, 148, 8, 10, 64⟩,
  ⟨157, 1, 8, 6, 46⟩,
  ⟨157, 4, 8, 6, 46⟩,
  ⟨157, 5, 8, 8, 72⟩,
  ⟨157, 8, 8, 8, 46⟩,
  ⟨157, 9, 8, 8, 72⟩,
  ⟨157, 16, 8, 8, 46⟩,
  ⟨157, 20, 8, 8, 72⟩,
  ⟨157, 128, 8, 8, 46⟩,
  ⟨157, 129, 8, 8, 72⟩,
  ⟨157, 132, 8, 8, 72⟩,
  ⟨157, 133, 8, 10, 84⟩,
  ⟨157, 136, 8, 10, 72⟩,
  ⟨157, 137, 6, 10, 84⟩,
  ⟨157, 144, 8, 10, 72⟩,
  ⟨157, 148, 6, 10, 84⟩,
  ⟨158, 2, 8, 6, 46⟩,
  ⟨158, 4, 8, 8, 46⟩,
  ⟨158, 8, 8, 8, 46⟩,
  ⟨158, 10, 8, 8, 72⟩,
  ⟨158, 16, 8, 6, 46⟩,
  ⟨158, 18, 8, 8, 72⟩,
  ⟨158, 20, 8, 8, 72⟩,
  ⟨158, 128, 8, 8, 46⟩,
  ⟨158, 130, 8, 8, 72⟩,
  ⟨158, 132, 8, 10, 72⟩,
  ⟨158, 136, 8, 10, 72⟩,
  ⟨158, 138, 6, 10, 84⟩,
  ⟨158, 144, 8, 8, 72⟩,
  ⟨158, 146, 8, 10, 84⟩,
  ⟨158, 148, 6, 10, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange154Keys : erdos1011PriceS9A6L5EdgeRange154Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange154Domain 154 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange154Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange154Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange154 {R J : Nat}
    (hR : 154 ≤ R ∧ R < 159) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange154Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange154Keys erdos1011PriceS9A6L5EdgeRange154Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange154
